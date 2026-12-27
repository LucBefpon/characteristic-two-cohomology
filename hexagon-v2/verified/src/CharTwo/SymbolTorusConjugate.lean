import CharTwo.SymbolTorusConjugateFamily

/-!
# Conjugacy of tori in any connected closed subgroup

For each of the two tori, a power mapping its neutral centralizer
into the torus suffices. The two open conjugation families have
a common point and the inclusions furnished by detection there
give the required conjugacy.
-/
namespace CharTwo.AffineGroup.Torus
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r l : ℕ} {T : G.Torus r} {S : G.Torus l} {H : Subgroup (G.Point K)}
  {b : A} {g x y : G.Point K}

theorem Detecting.includes (p : T.Detecting H b) (hs : S.τ.range ≤ H)
    (hx : x ∈ T.central H) (hb : x.eval b ≠ 0) (hy : y ∈ S.central H)
    (hg : g ∈ H) (he : g⁻¹*y*g = x) : ∀ z ∈ S.τ.range, g⁻¹*z*g ∈ T.τ.range := by
  apply p.detects _ hx hb
  · exact fun z hz => H.mul_mem (H.mul_mem (H.inv_mem hg) (hs hz)) hg
  intro z hz
  have h := congrArg (fun a => g⁻¹*a*g)
    (Subgroup.mem_centralizer_iff.mp (S.central_commutes _ hy) _ hz).symm
  rw [← he]
  simpa only [mul_assoc,mul_inv_cancel_left] using h

variable [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

theorem conjugacy (T : G.Torus r) (s : G.Smooth) (S : G.Torus l)
    (hH : G.Closed (H : Set (G.Point K))) (hc : G.Connected (H : Set (G.Point K)))
    (ht : T.τ.range ≤ H) (hs : S.τ.range ≤ H) (bt : T.PowerBound H) (bs : S.PowerBound H) :
    ∃ g ∈ H, ∀ x, x ∈ T.τ.range ↔ g⁻¹*x*g ∈ S.τ.range := by
  obtain ⟨b,hb⟩ := bt.family s hH hc ht
  obtain ⟨c,hc'⟩ := bs.family s hH hc hs
  have pb := conjugatePatch_parametrized hH (T.central_closed hH) b
  have pc := conjugatePatch_parametrized hH (S.central_closed hH) c
  obtain ⟨z,⟨u,hu,x,⟨hx,hx'⟩,rfl⟩,v,hv,y,⟨hy,hy'⟩,he⟩ :=
    pb.meet pc hc hb.dense hc'.dense
  let g := u*v⁻¹
  have hg : g ∈ H := H.mul_mem hu (H.inv_mem hv)
  have hxy : g⁻¹*x*g = y := by
    have h := congrArg (fun a => v*a*v⁻¹) he.symm
    simpa only [g,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using h
  have hyx : (g⁻¹)⁻¹*y*g⁻¹ = x := by
    rw [← hxy,inv_inv]
    simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
  refine ⟨g,hg,fun z => ⟨hc'.includes ht hy hy' hx hg hxy z,fun hz => ?_⟩⟩
  have h := hb.includes hs hx hx' hy (H.inv_mem hg) hyx _ hz
  simpa only [inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using h

theorem SelfCentralizing.central_eq (h : T.SelfCentralizing) (s : G.Smooth) (ht : T.τ.range ≤ H) :
    T.central H = T.τ.range := by
  apply le_antisymm _ (T.le_central ht)
  exact (T.central_connected H).le_of_tangent s T.closed (T.le_central ht)
    (fun _ hv => h _ (T.central_weight hv)) T.connected_points

theorem SelfCentralizing.powerBound (h : T.SelfCentralizing) (s : G.Smooth) (ht : T.τ.range ≤ H) :
    T.PowerBound H := by
  refine ⟨1,Nat.one_pos,fun x hx => ?_⟩
  rw [pow_one]
  rwa [h.central_eq s ht] at hx

end
end CharTwo.AffineGroup.Torus
