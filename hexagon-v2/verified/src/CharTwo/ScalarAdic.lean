import CharTwo.ScalarGraded
import CharTwo.ScalarDifferential
import CharTwo.ScalarEquiv
import CharTwo.SymbolCohomology

/-!
# Scalar extension of the first-kernel cohomology ring

The differential on the associated graded of the identity ideal is
induced by the additive transfer. It commutes with base change before
any identifications with a polynomial ring. The actual bar cohomology
rings are compared via the two intrinsic adic comparisons.
-/
namespace CharTwo.AffineGroup
open Symbol Frontier.Tate
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L]

theorem extend_mem {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    Scalar.incl K L A a ∈ (G.extendField L).m ^ q := by
  rw [← G.extendField_pow]
  exact Ideal.mem_map_of_mem _ ha

theorem scalarAdic_term {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    G.scalarAdic L (term (adic G.m) q a ha) =
      term (adic (G.extendField L).m) q (Scalar.incl K L A a) (G.extend_mem L ha) :=
  Scalar.graded_term _ (W := adic G.m) (V := adic (G.extendField L).m) (G.extendField_pow L) ha

theorem scalarAdic_linear (a : A) :
    G.scalarAdic L (G.linearSymbol a) = (G.extendField L).linearSymbol (Scalar.incl K L A a) := by
  rw [G.linearSymbol_apply,G.scalarAdic_term,linearSymbol_apply]
  apply term_congr _
  rw [centered_apply,centered_apply,map_sub,(Scalar.Extends.original K L A).scalar]
  rw [Scalar.incl_apply,G.extendField_ε]

variable [CharP K 2] [CharP L 2]

theorem scalarAdic_d (x : G.Adic) :
    G.scalarAdic L (G.adicD.d x) = (G.extendField L).adicD.d (G.scalarAdic L x) := by
  induction x using gr_induction (adic G.m) with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom q a ha =>
    rw [G.adicD_term,G.scalarAdic_term,G.scalarAdic_term,adicD_term]
    exact term_congr _ (by rw [transfer_apply,transfer_apply,map_add,G.extendField_inv])

def scalarAdicH : G.adicD.H →+* (G.extendField L).adicD.H :=
  Scalar.mapH _ _ (G.scalarAdic L) (G.scalarAdic_d L)

theorem scalarAdicH_extends : Scalar.Extends K L (A := G.adicD.H) (B := (G.extendField L).adicD.H) (G.scalarAdicH L) :=
  (G.scalarAdic_extends L).cohomology _ _ (G.scalarAdic_d L)

variable [Algebra.FiniteType K A] (s : G.Smooth)

def scalarH : G.H →+* (G.extendField L).H :=
  ((G.extendField L).adicCupIso (s.extendField L)).toAlgHom.toRingHom.comp
    ((G.scalarAdicH L).comp (G.adicCupIso s).symm.toAlgHom.toRingHom)

theorem scalarH_adicCupIso (x : G.adicD.H) :
    G.scalarH L s (G.adicCupIso s x) =
      (G.extendField L).adicCupIso (s.extendField L) (G.scalarAdicH L x) := by
  change (G.extendField L).adicCupIso _ (G.scalarAdicH L ((G.adicCupIso s).symm _)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem scalarH_extends : Scalar.Extends K L (G.scalarH L s) :=
  (G.scalarAdicH_extends L).transport (G.adicCupIso s)
    ((G.extendField L).adicCupIso (s.extendField L)) fun x => (G.scalarH_adicCupIso L s x).symm

def extendH : L ⊗[K] G.H ≃ₐ[L] (G.extendField L).H := (G.scalarH_extends L s).equiv

theorem extendH_one (x : G.H) : G.extendH L s ((1 : L) ⊗ₜ[K] x) = G.scalarH L s x :=
  (G.scalarH_extends L s).equiv_one x

theorem extendH_tmul (c : L) (x : G.H) : G.extendH L s (c ⊗ₜ[K] x) = c • G.scalarH L s x :=
  (G.scalarH_extends L s).equiv_tmul c x

theorem scalarH_initialClass {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    G.scalarH L s (G.initialClass s a ha) =
      (G.extendField L).initialClass (s.extendField L) (G.scalarFixed L a) (G.extend_mem L ha) := by
  let := G.coordinate_char
  let := (G.extendField L).coordinate_char
  erw [← G.initialClass_adic s a ha,G.scalarH_adicCupIso L s,← (G.extendField L).initialClass_adic (s.extendField L)]
  apply congrArg ((G.extendField L).adicCupIso _)
  apply congrArg (G.extendField L).adicD.cls
  apply Subtype.ext
  exact G.scalarAdic_term L ha

end
end CharTwo.AffineGroup
