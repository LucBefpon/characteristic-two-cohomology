import CharTwo.SymbolHopf

/-!
# Linear symbols and the universal quadratic term

For the cotangent vector of `a`, the inversion differential equals the
convolution square of the universal first-order functional evaluated at
`a`. The argument is a tensor identity, so it remains valid over finite
ground fields and for nonreduced affine group schemes.
-/

namespace CharTwo.AffineGroup
open Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)

/-- Associated graded of the ambient identity ideal. -/
abbrev Adic := Gr (adic G.m)

/-- The linear term of a function at the identity. -/
def linearSymbol : A →ₗ[K] G.Adic :=
  initialLinear (W := adic G.m) G.centered 1 fun a => by
    rw [adic, pow_one]
    exact G.centered_mem a

theorem linearSymbol_apply (a : A) :
    G.linearSymbol a =
      term (adic G.m) 1 (G.centered a) (by rw [adic, pow_one]; exact G.centered_mem a) := rfl

theorem linearSymbol_mem {a : A} (ha : a ∈ G.m ^ 1) :
    G.linearSymbol a = term (adic G.m) 1 a ha := by
  rw [linearSymbol_apply]
  exact term_congr _ (G.centered_eq (by simpa only [pow_one] using ha))

theorem linearSymbol_eq_zero_iff (a : A) :
    G.linearSymbol a = 0 ↔ G.centered a ∈ G.m ^ 2 := by
  rw [linearSymbol_apply, term_eq_zero_iff]

theorem linearSymbol_zero {a : A} (ha : a ∈ G.m ^ 2) : G.linearSymbol a = 0 := by
  have ha₁ : a ∈ G.m ^ 1 := Ideal.pow_le_pow_right (by decide : 1 ≤ 2) ha
  rw [G.linearSymbol_mem ha₁, term_eq_zero_iff]
  exact ha

@[simp] theorem linearSymbol_scalar (c : K) : G.linearSymbol (algebraMap K A c) = 0 := by
  rw [linearSymbol_eq_zero_iff, centered_scalar]
  exact (G.m ^ 2).zero_mem

@[simp] theorem linearSymbol_centered (a : A) : G.linearSymbol (G.centered a) = G.linearSymbol a := by
  rw [centered_apply, map_sub, linearSymbol_scalar, sub_zero]

theorem linearSymbol_product (a b : A) :
    G.linearSymbol (a*b) = G.ε a • G.linearSymbol b + G.ε b • G.linearSymbol a := by
  have hm : G.centered a * G.centered b ∈ G.m ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (G.centered_mem a) (G.centered_mem b)
  have hz := G.linearSymbol_zero hm
  have he : G.centered a * G.centered b =
      a*b - (G.ε a • b + G.ε b • a) + algebraMap K A (G.ε a * G.ε b) := by
    rw [centered_apply, centered_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
    ring
  rw [he, map_add, linearSymbol_scalar, add_zero, map_sub, map_add, map_smul, map_smul] at hz
  exact sub_eq_zero.mp hz

theorem residue_term (a : A) :
    term (adic G.m) 0 a (mem_zero _ _) = algebraMap K G.Adic (G.ε a) := by
  rw [gr_algebraMap, term_eq_iff]
  change G.centered a ∈ G.m ^ 1
  rw [pow_one]
  exact G.centered_mem a

variable [CharP K 2]

/-- The associated graded cochain algebra obtained from inversion. -/
def adicD : Differential K G.Adic :=
  let := G.coordinate_char
  G.inversionTangent.differential K

theorem adicD_term {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    G.adicD.d (term (adic G.m) q a ha) =
       term (adic G.m) (q+1) (transfer G.σ.toRingHom a) (G.inversion_raises ha) := by
  let := G.coordinate_char
  exact G.inversionTangent.differential_term K ha

theorem transfer_centered (a : A) :
    transfer G.σ.toRingHom (G.centered a) = transfer G.σ.toRingHom a := by
  rw [centered_apply, map_sub]
  have he : transfer G.σ.toRingHom (algebraMap K A (G.ε a)) = 0 := by
    rw [transfer_apply, Fixes.scalar, twice K]
  rw [he, sub_zero]

theorem linearSymbol_inv (a : A) : G.linearSymbol (G.σ a) = G.linearSymbol a := by
  have hz := G.linearSymbol_zero (G.transfer_mem_sq a)
  rw [transfer_apply, map_add] at hz
  exact add_left_cancel (hz.trans (twice K (G.linearSymbol a)).symm)

theorem pair_symbol (t : A ⊗[K] A) :
    term (adic G.m) 2 (pair G.centeredInv G.centered t) (G.centered_conv_mem t) =
    pair G.linearSymbol G.linearSymbol t := by
  induction t using TensorProduct.inductionOn with
  | add t v ht hv =>
    rw [map_add (pair G.linearSymbol G.linearSymbol), ← ht, ← hv, term_add]
    exact term_congr _ (map_add _ _ _)
  | tmul a b =>
    rw [pair_tmul G.linearSymbol, ← G.linearSymbol_inv a, linearSymbol_apply,
      linearSymbol_apply, term_mul]
    exact term_congr _ (pair_tmul G.centeredInv G.centered a b)

/-- The degree-one symbol of transfer is dual to squaring on primitive
distributions. This is the coordinate-free inversion calculation. -/
theorem adicD_linear (a : A) :
    G.adicD.d (G.linearSymbol a) = G.conv G.linearSymbol G.linearSymbol a := by
  rw [linearSymbol_apply, G.adicD_term, conv_apply, ← G.pair_symbol]
  exact term_congr _ ((G.transfer_centered a).trans (G.transfer_centered_pair a))

end
end CharTwo.AffineGroup
