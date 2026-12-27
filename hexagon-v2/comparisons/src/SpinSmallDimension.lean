import SpinSplitLie
import PhaseTwo.ManuscriptLateSmallTop

/-!
# Dimension bounds for the exceptional representations

Put the last row on the diagonal to form a symmetric matrix in odd
dimension. In dimension four distribute the six independent entries
between two symmetric matrices of size two.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open PhaseTwo.ManuscriptLate.Small (spin₃ spin₄ spin₅)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] tensor_finiteType Sp.finite
variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

def symmetricPart : (Sp.group K n).lie →ₗ[K] Sp.M n K where
  toFun x := Sp.tangent x.val.lin * sympJ K n
  map_add' x y := by rw [← Matrix.add_mul]; rfl
  map_smul' u x := by rw [← Matrix.smul_mul]; rfl

theorem symmetric_fill (Z : Sp.M n K) (hz : Z.transpose = Z) :
    ∃ x : (Sp.group K n).lie, symmetricPart x = Z := by
  let X := Z * sympJ K n
  have hf : X.transpose * sympJ K n = sympJ K n * X := by
    rw [show X = Z * sympJ K n from rfl,Matrix.transpose_mul,Sp.transpose,hz,Matrix.mul_assoc]
  let y : Sp.Mat n (Trunc K 2) := ⟨identityPlus X,(Sp.dual_form K _).mpr hf⟩
  let g := (Sp.points K n (Trunc K 2)).symm y
  have hg : (Sp.points K n (Trunc K 2) g).val = identityPlus X :=
    congrArg Subtype.val ((Sp.points K n _).apply_symm_apply y)
  have ho : Point.extend (DualTest.origin K K) g = 1 := by
    apply (Sp.points K n K).injective
    rw [map_one]
    apply Subtype.ext
    change (Sp.points K n (Trunc K 2) g).val.map (DualTest.origin K K) = 1
    rw [hg,origin_identityPlus]
  refine ⟨ofSlope g ho,?_⟩
  change (Sp.points K n (Trunc K 2) g).val.map (DualTest.slope K K) * sympJ K n = _
  rw [hg,slope_identityPlus,show X = Z * sympJ K n from rfl,Matrix.mul_assoc,Sp.square,mul_one]

def withDiagonal : (ambient K n false).lie →ₗ[K] Sp.M n K where
  toFun x := pPart x + Matrix.diagonal (vPart x)
  map_add' x y := by rw [map_add,map_add,add_add_add_comm (pPart x) (Matrix.diagonal (vPart x)),Matrix.diagonal_add]; rfl
  map_smul' u x := by rw [map_smul,map_smul,RingHom.id_apply,Matrix.diagonal_smul,smul_add]

theorem withDiagonal_injective : Function.Injective (withDiagonal (K := K) (n := n)) := by
  intro x y he
  change pPart x + Matrix.diagonal (vPart x) = pPart y + Matrix.diagonal (vPart y) at he
  have hv : vPart x = vPart y := by
    funext i
    simpa only [Matrix.add_apply,(entries x).1.diag,(entries y).1.diag,zero_add,
      Matrix.diagonal_apply_eq] using congrArg (fun a : Sp.M n K => a i i) he
  rw [hv] at he
  exact entries_ext (add_right_cancel he) hv

theorem odd_bound (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    Module.finrank K (ambient K n false).lie ≤ Module.finrank K (Sp.group K n).lie := by
  apply bound_from_coordinates withDiagonal symmetricPart withDiagonal_injective
  intro x
  apply symmetric_fill
  change (pPart x + Matrix.diagonal (vPart x)).transpose = _
  rw [Matrix.transpose_add,Matrix.diagonal_transpose]
  exact congrArg (· + Matrix.diagonal (vPart x))
    (Matrix.ext fun i j => (entries x).1.symm j i)

def pack (a b c : K) : Sp.M 1 K := !![a,b;b,c]

omit [CharP K 2] [Field K] in
theorem pack_symm (a b c : K) : (pack a b c).transpose = pack a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

omit [CharP K 2] [Field K] in
theorem pack_inj {a b c d e f : K} (h : pack a b c = pack d e f) :
    a = d ∧ b = e ∧ c = f :=
  ⟨congrArg (fun z : Sp.M 1 K => z 0 0) h,congrArg (fun z : Sp.M 1 K => z 0 1) h,
    congrArg (fun z : Sp.M 1 K => z 1 1) h⟩

def halves : (ambient K 2 true).lie →ₗ[K] Sp.M 1 K × Sp.M 1 K where
  toFun x := (pack (pPart x 0 1) (pPart x 0 2) (pPart x 0 3),
    pack (pPart x 1 2) (pPart x 1 3) (pPart x 2 3))
  map_add' x y := by
    rw [map_add]
    apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  map_smul' u x := by
    rw [map_smul]
    apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem halves_injective : Function.Injective (halves (K := K)) := by
  intro x y he
  obtain ⟨a,b,c⟩ := pack_inj (congrArg Prod.fst he)
  obtain ⟨d,e,f⟩ := pack_inj (congrArg Prod.snd he)
  apply entries_ext _ (((entries x).2.1 rfl).trans ((entries y).2.1 rfl).symm)
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | exact ((entries x).1.diag _).trans ((entries y).1.diag _).symm
          | assumption
          | rwa [(entries x).1.symm,(entries y).1.symm]

def paired : (spin₄ K).lie →ₗ[K] Sp.M 1 K × Sp.M 1 K :=
  (symmetricPart.comp (fstHom (spin₃ K) (spin₃ K)).tangent).prod
    (symmetricPart.comp (sndHom (spin₃ K) (spin₃ K)).tangent)

omit [CharP K 2] in
theorem pair_lie (u v : (spin₃ K).lie) :
    ∃ z : (spin₄ K).lie, paired z = (symmetricPart u,symmetricPart v) := by
  let H := spin₃ K
  obtain ⟨x,hx⟩ := (Product.points H H (Trunc K 2)).surjective
    (DualTest.point (lie_derives u),DualTest.point (lie_derives v))
  have ha : (fstHom H H).point x = DualTest.point (lie_derives u) := congrArg Prod.fst hx
  have hb : (sndHom H H).point x = DualTest.point (lie_derives v) := congrArg Prod.snd hx
  have ho : Point.extend (DualTest.origin K K) x = 1 := by
    apply Product.point_ext H H
    · rw [CoverCommutator.extend_point,ha,point_origin,map_one]
    rw [CoverCommutator.extend_point,hb,point_origin,map_one]
  have hl (π : (spin₄ K).Hom H) (y : H.lie) (h : π.point x = DualTest.point (lie_derives y)) :
      π.tangent (ofSlope x ho) = y := by
    apply Subtype.ext
    apply Dual.ext
    intro a
    have he := point_slope (lie_derives y)
    rw [← h] at he
    exact LinearMap.congr_fun he a
  exact ⟨ofSlope x ho,Prod.ext (congrArg symmetricPart (hl _ u ha))
    (congrArg symmetricPart (hl _ v hb))⟩

theorem four_bound (K : Type) [Field K] [CharP K 2] :
    Module.finrank K (ambient K 2 true).lie ≤ Module.finrank K (spin₄ K).lie := by
  apply bound_from_coordinates halves paired halves_injective
  intro x
  obtain ⟨u,hu⟩ := symmetric_fill (halves x).1 (pack_symm _ _ _)
  obtain ⟨v,hv⟩ := symmetric_fill (halves x).2 (pack_symm _ _ _)
  obtain ⟨z,hz⟩ := pair_lie u v
  exact ⟨z,hz.trans (Prod.ext hu hv)⟩

end
end PhaseTwo.ManuscriptLate.SpinComparison
