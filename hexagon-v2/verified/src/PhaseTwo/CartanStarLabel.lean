import PhaseTwo.CartanStarGeometric
import PhaseTwo.CartanStarAligned
import PhaseTwo.CartanGrade
import PhaseTwo.GaloisBlockAddition

/-! # The intrinsic permutation on Cartan summands is the star action on labels -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open GaloisAction
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
    {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
variable [CharP E 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

/-- Any extension of the automorphism and any inner alignment of the transported
positive pair give the same action on Cartan labels. The lattice map of an
alignment goes in the reverse direction. -/
theorem star (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b))
    {g : ((G.extendField E).extendField L).Point L}
    (c : (Isomorphism.inner g).Alignment ((move G E σ).flag F) F)
    (i : d.Λ) : c.e ((u.system red hs).move τ i).val = i.val := by
  let s := u.system red hs
  let j := s.move τ i
  let π := test (HeightField.action E X) L
  obtain ⟨x,hx,hp,hn⟩ := highest u.iso (red.extendField E) hs i
  let z := (1:L) ⊗ₜ[E] permute τ x
  have h0 := (geometric_test u.factor hs i.val ((1:L) ⊗ₜ[E] x)).mp
    (Submodule.tmul_mem_baseChange_of_mem _ hx)
  have h1 := transported_weight (F := F) h X i.val x h0
  have h2 := align_test (move G E σ) c π i.val z h1
  have hproj : s.pr j (permute τ x) = permute τ x :=
    (s.move_pr τ i x).trans (congrArg (permute τ) hp)
  have hz : (s.pr j).baseChange L z = z := by
    unfold z
    rw [LinearMap.baseChange_tmul,hproj]
  have hnz : z ≠ 0 := by
    intro he
    apply GaloisBlock.System.permute_ne_zero τ hn
    apply GaloisProjection.one_injective (K := E) L
    exact he.trans (TensorProduct.tmul_zero _ _).symm
  have hp' := test_stable (HeightField.action E X) g⁻¹ (u.equivariant red j) hz
  have hn' := test_ne_zero (HeightField.action E X) g⁻¹ hnz
  let sep := ((G.extendField E).extendField L).separating_of_smooth
    ((red.extendField E).extendField L).smooth
  have hh : d.height j.val ≤ d.height (c.e.symm i.val) := by
    rw [align_height (move G E σ) c sep d i.val]
    exact ((u.gradeHeight red hs).move_grade τ i).le
  have he := geometric_highest_unique u.iso u.factor (red.extendField E) hs j hh h2 hp' hn'
  exact (congrArg c.e he.symm).trans (c.e.apply_symm_apply i.val)

end
end PhaseTwo.CartanStar
