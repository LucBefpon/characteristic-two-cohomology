import PhaseTwo.YonedaScalarDegree

/-! # The coaction on each module in the diagram after change of field -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 255000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
local notation "B" => AffineGroup.Dist (G.extendField L)
variable {n : ℕ}

theorem separate {M : Type} [AddCommGroup M] [Module L M]
    {x y : M ⊗[L] (G.extendField L).First}
    (h : ∀ a : G.Dist, FiniteGroup.slice (F a).lin x = FiniteGroup.slice (F a).lin y) :
    x = y := by
  apply FiniteGroup.slice_ext_right
  intro u
  obtain ⟨z,hz⟩ := (G.extendDist L).surjective (Dual.ofLin (G.extendField L).firstGroup u)
  have eq : (G.extendDist L z).lin = u := congrArg Dual.lin hz
  rw [← eq]
  clear hz eq
  induction z using TensorProduct.inductionOn with
  | add s r hs hr => rw [map_add,Dual.lin_add,FiniteGroup.slice_add,FiniteGroup.slice_add,hs,hr]
  | tmul c a =>
    rw [G.extendDist_tmul,Dual.lin_smul,FiniteGroup.slice_smul,FiniteGroup.slice_smul,h]

theorem coaction_tensor {M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module L N] (i : M →+ N)
    (hi : ∀ (c : K) x, i (c • x) = algebraMap K L c • i x)
    {x : M ⊗[K] G.First} {y : N ⊗[L] (G.extendField L).First}
    (h : ∀ a : G.Dist, FiniteGroup.slice (F a).lin y = i (FiniteGroup.slice a.lin x))
    {ι : Type} (s : Finset ι) (m : ι → M) (b : ι → G.First)
    (hx : x = ∑ k ∈ s, m k ⊗ₜ[K] b k) :
    y = ∑ k ∈ s, i (m k) ⊗ₜ[L] G.scalarFirst L (b k) := by
  apply separate G
  intro a
  rw [h,hx,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [FiniteGroup.slice_simple,FiniteGroup.slice_simple,G.scalarDist_apply,hi]

variable {X : Rational.Rep G.firstGroup} {Y : Rational.Rep (G.extendField L).firstGroup}

omit [Algebra.FiniteType K A] in
theorem rep_smul (i : X.V →ₛₗ[F] Y.V) (c : K) (x : X.V) :
    i (c • x) = algebraMap K L c • i x := by
  rw [← IsScalarTower.algebraMap_smul G.Dist c x,map_smulₛₗ,
    Algebra.algebraMap_eq_smul_one,G.scalarDist_smul,map_one,smul_assoc,one_smul]

theorem rep_coaction (i : X.V →ₛₗ[F] Y.V) (x : X.V)
    {ι : Type} (s : Finset ι) (m : ι → X.V) (b : ι → G.First)
    (hx : X.ρ.coact x = ∑ k ∈ s, m k ⊗ₜ[K] b k) :
    Y.ρ.coact (i x) = ∑ k ∈ s, i (m k) ⊗ₜ[L] G.scalarFirst L (b k) := by
  apply coaction_tensor G i.toAddMonoidHom (rep_smul G i) _ s m b hx
  intro a
  change Y.ρ.action (F a) (i x) = i (X.ρ.action a x)
  rw [Y.acts,X.acts,map_smulₛₗ]

end
end PhaseTwo.YonedaScalar
