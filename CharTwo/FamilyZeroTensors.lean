import CharTwo.FamilyZero
import CharTwo.FamilyPoint

/-!
# The base-changed complex at the origin

These equivalences use the actual tensor product for X ↦ 0. The final
one is characterized on cohomology classes by the polynomial cocycle,
including nonhomogeneous sums.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]


theorem algebraMap_X :
    algebraMap (Polynomial K) (Rees K W) Polynomial.X = t K W :=
  Polynomial.aeval_X _

variable {S : Type} [CommRing S] [Algebra K S] (f : Rees K W →ₐ[K] S)
  (hf : Function.Surjective f) (h0 : ∀ a, f a = 0 ↔ t K W ∣ a)

local instance : Algebra (Polynomial K) K := point (0 : K)

def origin (hf : Function.Surjective f) (h0 : ∀ a, f a = 0 ↔ t K W ∣ a) :
    TensorProduct (Polynomial K) K (Rees K W) ≃ₐ[K] S :=
  pointEquiv 0 f (by rw [algebraMap_X,map_zero]; exact (h0 _).mpr dvd_rfl)
    hf fun x hx => by rw [algebraMap_X,map_zero,sub_zero]; exact (h0 x).mp hx

open scoped TensorProduct

theorem origin_tmul (a : K) (x : Rees K W) :
    origin K W f hf h0 (a ⊗ₜ[Polynomial K] x) = a • f x :=
  pointMap_tmul 0 f (by rw [algebraMap_X,map_zero]; exact (h0 _).mpr dvd_rfl) a x

end
end CharTwo.Family

namespace CharTwo.AffineGroup
noncomputable section
open Family Symbol Frontier.Tate
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]


variable {G : AffineGroup K A} [Algebra.FiniteType K A]

namespace Reductive
variable (h : G.Reductive)

local instance : Algebra (Polynomial K) K := point (0 : K)

def adicAtZero : K ⊗[Polynomial K] G.adicRees ≃ₐ[K] G.Q :=
  origin K (adic G.m) h.specialAdic h.specialAdic_onto h.specialAdic_zero

def tateAtZero : K ⊗[Polynomial K] G.tateRees ≃ₐ[K] G.FirstExt :=
  origin K G.F h.specialTate h.specialTate_onto h.specialTate_zero

theorem adicAtZero_tmul (a : K) (x : G.adicRees) :
    h.adicAtZero (a ⊗ₜ[Polynomial K] x) = a • h.specialAdic x :=
  origin_tmul _ _ _ _ _ _ _

theorem tateAtZero_tmul (a : K) (x : G.tateRees) :
    h.tateAtZero (a ⊗ₜ[Polynomial K] x) = a • h.specialTate x :=
  origin_tmul _ _ _ _ _ _ _

theorem adicAtZero_chain (x : K ⊗[Polynomial K] G.adicRees) :
    G.polyD.d (h.adicAtZero x) = h.adicAtZero ((G.relativeComplex.change K).d x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a x => rw [adicAtZero_tmul,G.polyD.d.map_smul,h.specialAdic_chain,
      Periodic.change_tmul,adicAtZero_tmul]

def relativeAtZero : (G.relativeComplex.change K).H ≃ₐ[K] G.FirstExt :=
  (h.relativeAfter K).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) h.relativeComparison).trans h.tateAtZero)

theorem relativeAtZero_tmul (a : K) (y : G.relativeComplex.H) :
    h.relativeAtZero (G.relativeComplex.canonical K (a ⊗ₜ[Polynomial K] y)) =
      a • h.specialTate (h.relativeComparison y) := by
  change h.relativeAtZero (h.relativeAfter K (a ⊗ₜ[Polynomial K] y)) = _
  rw [relativeAtZero, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.trans_apply, ← tateAtZero_tmul]
  exact congrArg h.tateAtZero (Algebra.TensorProduct.map_tmul (AlgHom.id K K) h.relativeComparison.toAlgHom a y)

theorem relativeAtZero_class (z : G.relativeComplex.cycles) :
    G.extComparison (h.relativeAtZero
      ((G.relativeComplex.change K).cls (G.relativeComplex.includeCycle K z))) =
      G.polyD.cls (h.reducePolynomial z) := by
  have he := h.relativeAtZero_tmul 1 (G.relativeComplex.cls z)
  rw [Periodic.canonical_tmul,one_smul,one_smul] at he
  rw [he,h.relative_square]

include h in
theorem origin_onto_cycles : Function.Surjective (G.relativeComplex.includeCycle K) := by
  intro y
  have hy : G.polyD.d (h.adicAtZero y.val) = 0 :=
    (h.adicAtZero_chain y.val).trans (by rw [Periodic.d_cycle,map_zero])
  obtain ⟨x,hx,he⟩ := h.special_lift hy
  refine ⟨⟨x,hx⟩,Subtype.ext (h.adicAtZero.injective ?_)⟩
  rw [Periodic.includeCycle_val,adicAtZero_tmul,one_smul]
  exact he

def polynomialCycle (y : (G.relativeComplex.change K).cycles) : G.polyD.cycles :=
  ⟨h.adicAtZero y.val,(h.adicAtZero_chain y.val).trans (by rw [Periodic.d_cycle,map_zero])⟩

theorem relativeAtZero_formula (y : (G.relativeComplex.change K).cycles) :
    G.extComparison (h.relativeAtZero ((G.relativeComplex.change K).cls y)) =
      G.polyD.cls (h.polynomialCycle y) := by
  obtain ⟨z,rfl⟩ := h.origin_onto_cycles y
  rw [h.relativeAtZero_class]
  apply congrArg G.polyD.cls
  apply Subtype.ext
  change h.specialAdic _ = h.adicAtZero (G.relativeComplex.includeCycle K z).val
  rw [Periodic.includeCycle_val,adicAtZero_tmul,one_smul]

end Reductive
end
end CharTwo.AffineGroup
