import PhaseTwo.ManuscriptLateSpOrbitRing
import PhaseTwo.ManuscriptLatePfAltInvariants

/-! # Corollary 12.4, the alternating symplectic rank locus is one orbit closure -/
namespace PhaseTwo.ManuscriptLate.Sp
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open Minors (gram RankRing frameMap witness Family)
open Pf (select Rect ordinary)
variable {r : ℕ}
open PhaseTwo.Orbit PhaseTwo.Multiplicity
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
attribute [local instance] finite
variable [CharP K 2] [IsAlgClosed K]
open Pf (pointP alternating AltRing Alternating)
attribute [local instance] Pf.alt_domain Pf.alt_char

theorem point_congruence [CharP R 2] (g Z : M n R) (hs : Z.transpose = Z) :
    pointP (g * Z * g.transpose) =
      g.map (frobenius R 2) * pointP Z * (g.map (frobenius R 2)).transpose := by
  rw [Pf.point_decompose,Pf.diag_product hs,Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,
    Pf.point_decompose,mul_add,add_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

theorem cut_congruence [CharP R 2] (g Z : M n R) (h : Minors.Cut r Z) :
    Minors.Cut r (g * Z * g.transpose) := by
  intro I H hi
  rw [Minors.cauchy_binet]
  apply Finset.sum_eq_zero
  intro J _
  suffices Minors.minor (g*Z) I J = 0 by rw [this,zero_mul]
  rw [Minors.cauchy_binet]
  apply Finset.sum_eq_zero
  intro U _
  by_cases hh : I.card = U.card
  · rw [h U J (hi.trans_eq hh),mul_zero]
  rw [Minors.minor_wrong _ _ _ hh,zero_mul]

theorem move_alt [CharP R 2] {Z : M n R} (ha : Alternating Z)
    (hz : Z * sympJ R n * Z = 0) (g : Mat n R) :
    Alternating (g.val * Z * g.val.transpose) ∧
    g.val * Z * g.val.transpose * sympJ R n * (g.val * Z * g.val.transpose) = 0 := by
  have hs : Z.transpose = Z := Matrix.ext fun _ _ => ha.symm _ _
  have ht : (g.val * Z * g.val.transpose).transpose = g.val * Z * g.val.transpose := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hs,← mul_assoc]
  have hd := Pf.diag_product hs g.val
  rw [show Z.diag = 0 from funext ha.diag,Matrix.mulVec_zero] at hd
  refine ⟨⟨fun i j => congrArg (fun m => m j i) ht,fun i => congrFun hd i⟩,?_⟩
  simp only [mul_assoc]
  rw [← mul_assoc g.val.transpose,← mul_assoc (g.val.transpose * _),g.property,
    ← mul_assoc Z,← mul_assoc (Z * _),hz,zero_mul,mul_zero]

omit [CharP K 2] [IsAlgClosed K] in
theorem altOrigin_map (f : R →+* S) (n r : ℕ) :
    f.mapMatrix (pointP (origin n r R)) = pointP (origin n r S) := by
  rw [← origin_map f n r]
  ext i j
  simp [pointP]

omit [IsAlgClosed K] in
theorem altOrigin_facts (K : Type) [Field K] [CharP K 2] (n r : ℕ) :
    let Z := pointP (origin n r K)
    Alternating Z ∧ Z * sympJ K n * Z = 0 ∧ Minors.Cut r Z :=
  ⟨Pf.point_alt (Minors.gram_transpose _ _),
    Pf.point_matrix (Minors.gram_transpose _ _) (origin_square _ _ _),
    Pf.weighted_cut _ _ (fun _ hi => ite_eq_right (not_lt.mpr hi))⟩

theorem alt_generic_zero {b : MatPoly (Letter n) K} {x : Null (group K n)}
    (hx : Realizes x (pointP (origin n r K))) (h : orbitPull x b = 0) :
    evalMatrix (pointP (witness K n r)) b = 0 := by
  let A := Family n K
  let L := AlgebraicClosure (FractionRing A)
  let f := (algebraMap (FractionRing A) L).comp (algebraMap A (FractionRing A))
  have hf : Function.Injective f :=
    (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A (FractionRing A))
  let : Algebra K L := (f.comp (algebraMap K A)).toAlgebra
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let φ : Family n K →ₐ[K] L := { f with commutes' := fun _ => rfl }
  obtain ⟨g,hg⟩ := generic_origin r φ.toRingHom hf
  obtain ⟨a,ha⟩ := (points K n L).surjective (Mat.map n (frobenius L 2) g)
  apply hf
  change φ (evalMatrix _ b) = φ 0
  rw [map_zero,← AlgHom.comp_apply,evalMatrix_comp,Pf.point_map]
  have he := orbitPull_test hx a
  rw [altOrigin_map,ha] at he
  have hg' : (witness K n r).map φ = _ := hg
  rw [hg',point_congruence _ (origin n r L) (Minors.gram_transpose _ _)]
  exact (DFunLike.congr_fun he.symm b).trans (by rw [AlgHom.comp_apply,h,map_zero])

end
end PhaseTwo.ManuscriptLate.Sp
