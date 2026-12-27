import PhaseTwo.RepLevi

/-!
# The dense opposite product for any closed Levi subgroup

The zero-weight tangent space is precisely the one in the connected
centralizer. Lift these directions through the immersion and use a
maximal torus cell in the Levi to integrate them. Positive and negative
weights are supplied by polynomial paths contracted by opposite flows.
-/
namespace PhaseTwo.Parity.Levi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Symbol
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {M : AffineGroup K B}
    {ι : M.Hom G} {r : ℕ} {T : G.Torus r} {η : CharTwo.Lattice r}

open scoped Pointwise

def directions (U L V : Subgroup (G.Point K)) : AddSubmonoid G.lie where
  carrier := {v | ∃ x y z : G.lie, Along (U : Set _) x ∧ Along (L : Set _) y ∧
    Along (V : Set _) z ∧ x+y+z = v}
  zero_mem' := ⟨0,0,0,Along.zero U.one_mem,Along.zero L.one_mem,Along.zero V.one_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,z,hx,hy,hz,rfl⟩ ⟨x',y',z',hx',hy',hz',rfl⟩
    refine ⟨_,_,_,hx.add hx' (fun _ hu _ hv => U.mul_mem hu hv),
      hy.add hy' (fun _ hu _ hv => L.mul_mem hu hv),hz.add hz' (fun _ hu _ hv => V.mul_mem hu hv),?_⟩
    rw [add_add_add_comm x x' y y',add_add_add_comm]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]

theorem image_along (redM : M.Reductive) (hc : ι.ClosedImmersion) {v : G.lie}
    (hv : v ∈ subgroupLie (ι.point (R := K)).range) :
    Along ((ι.point (R := K)).range : Set _) v := by
  obtain ⟨w,rfl⟩ := tangent_lift hc hv
  obtain ⟨F⟩ := flag_existence K M redM
  obtain ⟨d⟩ := F.data_exists redM
  obtain ⟨rank,_⟩ := root_structure K M redM F d
  let := M.finite_lie
  obtain ⟨μ,hμ,_⟩ := F.T.regular_line_exists F.T.local_split
  obtain ⟨f,hf,_⟩ := F.T.cell_directions rank.central hμ redM w
  refine ⟨fun t => ι.point (f t),fun a => ?_,fun t => ⟨f t,rfl⟩⟩
  simpa only [Hom.point_eval, Hom.tangent_apply, Hom.counit] using hf (ι.pull a)

variable [Algebra.FiniteType K A]

theorem weight_direction (redM : M.Reductive) (redG : G.Reductive)
    (hc : ι.ClosedImmersion) (hT : (ι.point (R := K)).range = T.central ⊤)
    (hr : T.RegularLine η) {a : CharTwo.Lattice r} {v : G.lie}
    (hw : T.Weight a v) (hn : v ≠ 0) :
    v ∈ directions (T.rising (-η)) (ι.point (R := K)).range (T.rising η) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨0,v,0,Along.zero (T.rising _).one_mem,image_along redM hc ?_,
      Along.zero (T.rising _).one_mem,by simp⟩
    rw [hT]
    have hcl : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
      fun _ h => (h (Subgroup.mem_top _)).elim
    apply (T.central_lie hcl (redG.connected K) le_top).mpr
    refine ⟨?_,hw⟩
    intro a ha
    have he : a = 0 := G.separating_of_smooth redG.smooth fun g => by
      rw [ha g (Subgroup.mem_top _),map_zero]
    rw [he,map_zero]
  let p := T.weightPath redG ha hw
  rcases lt_or_gt_of_ne (hr _ ha _ hn hw) with h|h
  · have h' : 0 < a.pair (-η) := by rw [Torus.reverse_pair]; omega
    exact ⟨v,0,0,⟨_,p.velocity,fun t => p.rising h' t⟩,
      Along.zero (ι.point (R := K)).range.one_mem,Along.zero (T.rising _).one_mem,by simp⟩
  exact ⟨0,0,v,Along.zero (T.rising _).one_mem,Along.zero (ι.point (R := K)).range.one_mem,
    ⟨_,p.velocity,fun t => p.rising h t⟩,by simp⟩

theorem dense (redM : M.Reductive) (redG : G.Reductive)
    (hc : ι.ClosedImmersion) (hT : (ι.point (R := K)).range = T.central ⊤)
    (hr : T.RegularLine η) {a : A}
    (ha : ∀ l ∈ T.rising (-η), ∀ m : M.Point K, ∀ u ∈ T.rising η,
      (l * ι.point m * u).eval a = 0) : a = 0 := by
  let := redG.domain
  let S := (T.rising (-η) : Set (G.Point K)) * ((ι.point (R := K)).range : Set (G.Point K)) *
    (T.rising η : Set (G.Point K))
  have hS : G.AllDirections S := by
    intro v
    obtain ⟨I,w,hw,he⟩ := T.ad_expansion v
    have hv : v ∈ directions (T.rising (-η)) (ι.point (R := K)).range (T.rising η) := by
      rw [← he]
      exact AddSubmonoid.sum_mem _ fun i hi =>
        weight_direction redM redG hc hT hr (hw i hi).1 (hw i hi).2
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := hv
    exact (hx.mul hy).mul hz
  apply hS.dense
  rintro _ ⟨_,⟨l,hl,_,⟨m,rfl⟩,rfl⟩,u,hu,rfl⟩
  exact ha l hl m u hu

end
end PhaseTwo.Parity.Levi
