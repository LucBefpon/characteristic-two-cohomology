import CharTwo.SymbolPGLSign
import CharTwo.SymbolPGLParityAction
import CharTwo.SymbolPGLWeightTransfer

/-!
# The even subalgebra as the μ₂-invariants of the untwist

The central action on ordinary cohomology is trivial. On the inverse
scalar twist its invariants are precisely the actual restriction image
from PGL₂. Both degree-one generators fail the invariant equation.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
attribute [local instance] finite_type
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

theorem fixed_unmodified : centerFixed (S K).extAction = ⊤ := by
  apply top_unique
  intro x _
  rw [mem_centerFixed]
  intro R _ _ p g hg
  rw [kernel_fixes_ext K hg p]

theorem untwisted_scalar (c : K) :
    ∃ d, untwisted K (algebraMap K (P K) c) = algebraMap K (SLUntwisted K) d := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  refine ⟨d,?_⟩
  change Untwist.of K _ (SL2.cohomology K (algebraMap K (P K) c)) = _
  rw [AlgEquiv.commutes,Untwist.algebraMap_eq,hd]

theorem fixed_untwisted (p : P K) :
    untwisted K p ∈ centerFixed (slUntwist K) ↔ p ∈ E K :=
  parity_fixed (slUntwist K) (untwisted K) (untwisted_scalar K)
    (fun _ _ _ x _ _ he i => sign_generator K he x i) p

theorem central_criterion (x : (S K).FirstExt) :
    Untwist.of K _ x ∈ centerFixed (slUntwist K) ↔ x ∈ (projection K).pullExt.range := by
  obtain ⟨p,rfl⟩ := (SL2.cohomology K).surjective x
  exact (fixed_untwisted K p).trans (pullExt_range K p).symm

theorem index_one_nonfixed (i : Fin 2) :
    untwisted K (X i) ∈ Untwist.sub ((S K).FirstExtq 1) ∧
      untwisted K (X i) ∉ centerFixed (slUntwist K) := by
  exact ⟨(SL2.cohomology_degree K 1 (X i)).mpr (isHomogeneous_X K i),
    fun h => X_ne_zero i (odd_zero K odd_one (isHomogeneous_X K i) ((fixed_untwisted K _).mp h))⟩

theorem fixed_proper : centerFixed (slUntwist K) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro e
  exact (index_one_nonfixed K 0).2 (by rw [e];trivial)

theorem fixed_image :
    (Transfer.twist (projection K).pullExt).range = centerFixed (slUntwist K) := by
  ext x
  obtain ⟨y,rfl⟩ := (Untwist.of K (S K).FirstExt).surjective x
  rw [central_criterion]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u.val,congrArg Untwist.val hu⟩
  rintro ⟨z,hz⟩
  exact ⟨Untwist.of K _ z,congrArg (Untwist.of K (S K).FirstExt) hz⟩

end
end CharTwo.PGL2
