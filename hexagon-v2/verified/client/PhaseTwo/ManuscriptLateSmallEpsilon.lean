import PhaseTwo.ManuscriptLateSmallMaps

/-! # Corollary 12.4, differentiation of the vector maps over dual numbers -/
namespace PhaseTwo.ManuscriptLate.Small
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Representation
open CharTwo.ExtensionA204.ConcreteExamples
open Minors (Letter)
open SO (Space Vec Index Tail operator)
open Sp (M)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 160000
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [CommRing S]
    {G : AffineGroup K A} {n r s : ℕ} {alt : Bool}
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest

theorem bilinear (X Y P : M s R) :
    let φ := algebraMap R (Trunc R 2)
    identityPlus X * P.map φ * (identityPlus Y).transpose =
      P.map φ + epsilon R • (X * P + P * Y.transpose).map φ := by
  dsimp only
  rw [identityPlus,identityPlus,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul,
    add_mul,one_mul,mul_add,mul_one,add_mul,Matrix.map_add _ (map_add _),smul_add,
    Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,add_assoc]
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul]
  have ht (x : Trunc R 2) : epsilon R * (epsilon R * x) = 0 := by
    rw [← mul_assoc,epsilon_square,zero_mul]
  simp only [mul_assoc,mul_left_comm]
  simp only [ht,Finset.sum_const_zero,add_zero]

theorem tensor_differential (E : Realization n alt s R) (F : Realization n alt s (Trunc R 2))
    (U : SO.End n alt (Trunc R 2)) (T : SO.End n alt R) (X Y : M s R)
    (he : ∀ x, (E.e x).map (algebraMap R (Trunc R 2)) = F.e (algebraMap R (Trunc R 2) ∘ x))
    (h : ∀ x, E.e (T.mulVec x) = X * E.e x + E.e x * Y.transpose)
    (hu : ∀ x, F.e (U.mulVec x) = identityPlus X * F.e x * (identityPlus Y).transpose) :
    U = identityPlus T := by
  let φ := algebraMap R (Trunc R 2)
  have hh (x : Space n alt R) : U.mulVec (φ ∘ x) = (identityPlus T).mulVec (φ ∘ x) := by
    apply F.inj
    have hv : (T.map φ).mulVec (φ ∘ x) = φ ∘ (T.mulVec x) :=
      funext fun i => (φ.map_mulVec T x i).symm
    rw [hu,show F.e (φ ∘ x) = (E.e x).map φ from (he x).symm,bilinear,← h,he,he,
      identityPlus,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,hv,map_add,map_smul]
  ext i j
  have hs : φ ∘ Pi.single j 1 = Pi.single j 1 := by
    funext a
    by_cases hj : a = j
    · rw [hj,Function.comp_apply,Pi.single_eq_same,Pi.single_eq_same,map_one]
    rw [Function.comp_apply,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,map_zero]
  have ht := hh (Pi.single j 1)
  rw [hs,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at ht
  exact congrFun ht i

variable [CharP K 2] [Algebra.FiniteType K A]
attribute [local instance] Sp.finite

def generic (G : AffineGroup K A) :
    G.Point (Trunc G.Cone 2) := DualTest.point (G.vector_derives G.polyD.restrict)

theorem generic_sp (K : Type) [Field K] [CharP K 2] (n : ℕ) :
    (Sp.points K n _ (generic (Sp.group K n))).val =
      identityPlus (Sp.coneZ K n * sympJ _ n) := by
  rw [Sp.coneZ,mul_assoc,Sp.square,mul_one]
  exact Sp.tangent_dual _

theorem component (f : G.Hom (Sp.group K n)) :
    (Sp.points K n _ (f.point (generic G))).val =
      identityPlus ((Sp.coneZ K n).map f.pullN * sympJ _ n) := by
  let H := Sp.group K n
  let p := f.pullN.comp H.polyD.restrict
  have hh : f.point (generic G) = DualTest.point (H.vector_derives p) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change cut K 2 (Polynomial.C (algebraMap K G.Cone (G.ε (f.pull a))) +
      Polynomial.X * Polynomial.C (G.vector G.polyD.restrict (f.pull a))) =
      cut K 2 (Polynomial.C (algebraMap K G.Cone (H.ε a)) +
        Polynomial.X * Polynomial.C (H.vector p a))
    have he : p = G.polyD.restrict.comp f.pullQ := AlgHom.ext f.pullN_restrict
    rw [f.counit,he,f.vector_pull]
    rfl
  rw [hh,Sp.coneZ_apply,mul_assoc,Sp.square,mul_one]
  exact Sp.tangent_dual _

end
end PhaseTwo.ManuscriptLate.Small
