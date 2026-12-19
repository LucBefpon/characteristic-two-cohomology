import CharTwo.LocalResidualVariable

/-!
# Construction of the differential on the quotient

The first page contains the symmetric algebra on the middle space.
When the quadratic field descends, it acts on this algebra by the
residual derivation. In particular its square is zero before passing
to any further quotient.
-/

namespace CharTwo.Local.Pairs
noncomputable section
open MvPolynomial
variable {I J K : Type} [Field K]

def residualDer (F : Split (Slots I J) K) : Der J K :=
  mkDerivation K (residual F)

theorem residualDer_X (F : Split (Slots I J) K) (j : J) :
    residualDer F (X j) = residual F j := mkDerivation_X _ _ _

def Descends (F : Split (Slots I J) K) : Prop :=
  ∀ j, restrict (F.d₁ (X (z j))) = C (residual F j)

variable {F : Split (Slots I J) K} (h : Paired F) (hs : Descends F)

include hs in
theorem residual_chain_restrict (q : Q J K) :
    restrict (F.d₁ (rename z q)) = C (residualDer F q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, C_eq_algebraMap, C_eq_algebraMap K J, Derivation.map_algebraMap,
      Derivation.map_algebraMap, map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, hs, hp, restrict_z, restrict_rename, Derivation.leibniz, residualDer_X,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

variable [Finite I] [CharP K 2]

include hs in
theorem residual_first (q : Q J K) :
    F.induced.d (h.firstEquiv (C q)) = h.firstEquiv (C (residualDer F q)) := by
  rw [Paired.firstEquiv_apply, Paired.firstEquiv_apply, F.induced_cls, h.first_class_iff,
    F.onCycles_val, Paired.cycleMap_val, Paired.cycleMap_val, embed_C, embed_C,
    residual_chain_restrict hs, restrict_rename]

include h hs in
theorem residualDer_sq (q : Q J K) : residualDer F (residualDer F q) = 0 := by
  apply (C_injective I (Q J K))
  apply h.firstEquiv.injective
  rw [← residual_first h hs, ← residual_first h hs, F.induced.sq, map_zero, map_zero]

def residualD : Differential K (Q J K) :=
  ⟨residualDer F, residualDer_sq h hs⟩

theorem residualD_X (j : J) : (residualD h hs).d (X j) = residual F j := residualDer_X F j

theorem residualD_quadratic : Vertex.Quadratic (residualD h hs) :=
  fun j => by rw [residualD_X]; exact residual_hom _ _

theorem residualModel : Model F (residualD h hs) :=
  ⟨h, fun j => by rw [residualD_X]; exact hs j⟩

end
end CharTwo.Local.Pairs
