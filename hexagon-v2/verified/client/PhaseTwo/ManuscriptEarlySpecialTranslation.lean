import PhaseTwo.ManuscriptEarlySpecialExp
import PhaseTwo.ManuscriptEarlySpecialEmbedding

/-! # The coordinate pullback of the matrix translation -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

abbrev loci (n : ℕ) := (group K n).Involutions

def universal : {g : (group K n).Point (N K n) // g^2 = 1} := by
  let Y := Matrix.of (z K n)
  have hs : Y*Y = 0 := by
    ext i j
    apply cone_ext
    intro x
    rw [Matrix.mul_apply,map_sum,Matrix.zero_apply,map_zero]
    simp only [Y,map_mul,Matrix.of_apply,z_eval]
    exact congrArg (fun Z : MatrixN n K => Z i j) (matrix_square K x)
  have he : (1+Y)*(1+Y) = 1 := by
    rw [add_mul,one_mul,mul_add,mul_one,hs,add_zero,add_assoc,CharTwo.twice K,add_zero]
  let := G2SL4.reductive_cone_isDomain (group K n) (reductive K n) (flag K n) (data K n)
  let := CharP.of_ringHom_of_ne_zero (algebraMap K (N K n)) 2 (by decide)
  refine ⟨(points K n (N K n)).symm (.mk (1+Y) (det_one he)),?_⟩
  apply (points K n (N K n)).injective
  rw [pow_two,map_mul,map_one,MulEquiv.apply_symm_apply]
  exact Subtype.ext he

def translate : loci K n →ₐ[K] N K n :=
  let := (group K n).polyD.cone_reduced
  ((group K n).involutionPoints (R := N K n)).symm (universal K (n := n))

def u (n : ℕ) (i j : I n) : (group K n).Involutions :=
  Inversion.restrict (group K n).σ (entry K n i j)

theorem translate_u (i j : I n) :
    translate K (u K n i j) = (1 : MatrixN n (N K n)) i j + z K n i j := by
  change (universal K).val.eval (entry K n i j) = _
  unfold universal
  dsimp only
  rw [points_symm_eval]
  rfl

theorem translate_at (x : Null (group K n)) (a : (group K n).Involutions) :
    coneEval x.val x.property (translate K a) =
      involutionEval (exponent K x).val (exponent K x).property a := by
  have he : (coneEval x.val x.property).comp (universal K).val.eval =
      (exponent K x).val.eval := by
    apply hom_ext
    intro i j
    change coneEval x.val x.property (translate K (u K n i j)) = _
    rw [translate_u,map_add,z_eval,← points_entry,exponent_val,Matrix.add_apply,
      Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective (group K n).σ a
  exact DFunLike.congr_fun he a

theorem exponential (x : Null (group K n)) :
    exponent K x = expPoint (reductive K n) x := by
  apply expPoint_unique_of_arcs_and_frob_regular (reductive K n) (exponent K)
    (exponent_act K) (arcs K) _ x
  intro a
  exact ⟨(translate K a)^2,fun y => by rw [map_pow,translate_at]⟩

end
end PhaseTwo.Manuscript.Special
