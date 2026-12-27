import PhaseTwo.IntervalAmbient

/-!
# The residual open label on both integral character lattices

On the fixed torus the larger label acts by passage to a quotient.
On the central quotient its action is the restriction to the fixed
sublattice. These descriptions need no rational changes of basis.
-/
namespace PhaseTwo.Interval
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}
    {n y : G.Point K} {x : Null G} {red : G.Reductive}

variable [Algebra.FiniteType K B] {M : AffineGroup K B} {D : M.Flag} {dM : D.Data}
    {e : M.Hom G} {ρ : F.P →ₗ[ℤ] D.P} {v : F.P ≃ₗ[ℤ] F.P}
    {m m' : M.Point K} {u : D.P ≃ₗ[ℤ] D.P}

variable [Algebra.FiniteType K C] {Q : AffineGroup K C} {α : M.Hom Q}
    {redM : M.Reductive} {redQ : Q.Reductive} {z : Null Q}


variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {hρ : Function.Surjective ρ} {V : Q.Flag} {dQ : V.Data}
    {j : V.P →ₗ[ℤ] F.P} {u' : V.P ≃ₗ[ℤ] V.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem Transfer.openAt (h : Transfer α) (ht : V.plus = D.plus.map α.point)
    (ho : OpenAt D m) : OpenAt V (α.point m) := by
  obtain ⟨a,ha,ho'⟩ := ho
  obtain ⟨c,hc⟩ := h.squares a
  have he (l : M.Point K) : (α.point l).eval c = (l.eval a)^2 := by
    rw [Hom.point_eval,show α.pull c = a^2 from hc,map_pow]
  refine ⟨c,by rw [he];exact pow_ne_zero _ ha,?_⟩
  intro t ht' ht''
  obtain ⟨g,rfl⟩ := isConj_iff.mp ht'
  obtain ⟨g,rfl⟩ := h.pts.surjective g
  rw [← map_inv,← map_mul,← map_mul] at ht'' ⊢
  rw [he] at ht''
  obtain ⟨b,hb,hb'⟩ := ho' _ (isConj_iff.mpr ⟨g,rfl⟩)
    (fun h0 => ht'' (by rw [h0,zero_pow (by decide : 2 ≠ 0)]))
  exact ⟨α.point b,ht.symm ▸ (show α.point b ∈ D.plus.map α.point from ⟨_,hb,rfl⟩),
    by rw [← hb',map_mul,map_mul,map_inv]⟩

omit [Algebra.FiniteType K B] in
theorem Label.ambient (l : Label F D e n y m u) (red : G.Reductive) (d : F.Data)
    (hp : Placement F D e n ρ) (ho : OpenAt F y) (hv : F.Implements y v.toLinearMap)
    (hn : F.Implements n w.toLinearMap) :
    F.Implements (e.point m) (w.symm.trans v).toLinearMap := by
  obtain ⟨g,hg,_⟩ := hp.lift m u l.imp
  have hv' := open_cell_unique red d hg hv (l.upper.cell ho) (open_cell_self ho)
  subst g
  have ht := hg.mul hn.inv_equiv
  rw [mul_inv_cancel_right] at ht
  exact ht

omit [Algebra.FiniteType K B] [Algebra.FiniteType K C] in
theorem Label.project (l : Label F D e n y m u) (red : G.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hρ) (he : FixedEmbedding F n hs e)
    (b : FixedBase d w e dM ρ) (pr : Projected d w dQ j)
    (r : Residual.Transfer D V α (ρ.comp j)) (hp : Placement F D e n ρ)
    (ho : OpenAt F y) (hv : F.Implements y v.toLinearMap) (hn : F.Implements n w.toLinearMap) :
    ∃ u' : V.P ≃ₗ[ℤ] V.P, V.Implements (α.point m) u'.toLinearMap ∧
      ∀ a, j (u' a) = v (j a) := by
  obtain ⟨u',hu',hju⟩ := pr.restrict h p he b r (l.ambient red d hp ho hv hn)
  refine ⟨u',hu',fun a => ?_⟩
  rw [hju,LinearEquiv.trans_apply,show w.symm (j a) = j a from
    w.symm_apply_eq.mpr (pr.fixed a).symm]

theorem nontrivial (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (hne : n ≠ 1) :
    w ≠ LinearEquiv.refl ℤ F.P := by
  rintro rfl
  apply hne
  exact torus_square_injective F.T (torus_of_id red d hn) F.T.τ.range.one_mem
    (hi.trans (one_pow _).symm)


end
end PhaseTwo.Interval
