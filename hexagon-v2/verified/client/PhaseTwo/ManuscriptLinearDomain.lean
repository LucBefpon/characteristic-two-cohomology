import PhaseTwo.ManuscriptLinearIndependent
import CharTwo.VertexCharacters

/-! # Section 12, the square-zero ideal in the general linear case is prime -/
namespace PhaseTwo.ManuscriptLate.LinearCone
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 1050000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}


open MvPolynomial

theorem product_map [Algebra K R] [Algebra K S] (Y : Sq n R) (l : Pairs n) (φ : R →ₐ[K] S) :
    φ (product Y l) = product (Y.map φ) l := by
  induction l with
  | nil => exact map_one φ
  | cons x l ih =>
    change φ (minor Y x.1 x.2 * product Y l) = minor (Y.map φ) x.1 x.2 * product (Y.map φ) l
    rw [map_mul,ih]
    exact congrArg (· * product (Y.map φ) l) (minor_map _ _ _ φ.toRingHom)

theorem equations [IsDomain R] {Y : Sq n R} (hY : Y * Y = 0) : Equations Y := by
  have hn : IsNilpotent Y := ⟨2,by rw [sq,hY]⟩
  have he := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero
  refine ⟨hY,fun j hj => ?_⟩
  obtain ⟨hp,hb⟩ := hj.bounds
  rw [he,Fintype.card_fin,Polynomial.coeff_X_pow]
  split <;> first | rfl | omega

variable (K)
abbrev Ring (n : ℕ) := Poly n K ⧸ ideal K n
abbrev project (n : ℕ) := Ideal.Quotient.mkₐ K (ideal K n)
def eval (Y : Sq n R) [Algebra K R] : Poly n K →ₐ[K] R :=
  aeval (fun p : Fin n × Fin n => Y p.1 p.2)

theorem generic [Algebra K R] (Y : Sq n R) : (glGenMatrix K n).map (eval K Y) = Y :=
  Matrix.ext fun _ _ => aeval_X _ _

theorem contained [Algebra K R] [IsDomain R] {Y : Sq n R} (hY : Y * Y = 0) :
    ideal K n ≤ RingHom.ker (eval K Y).toRingHom := by
  rw [eval_ideal]
  change Equations ((glGenMatrix K n).map (eval K Y))
  rw [generic]
  exact equations hY

def detect (n : ℕ) : Ring K n →ₐ[K] Family n K :=
  Ideal.Quotient.liftₐ _ (eval K (test K n)) (fun _ h => contained K (test_square K n) h)

theorem detect_table (x : Standard n) :
    detect K n (atTable ((glGenMatrix K n).map (project K n)) x) = atTable (test K n) x := by
  have hm : ((glGenMatrix K n).map (project K n)).map (detect K n) = test K n :=
    Matrix.ext fun i j => aeval_X _ (i,j)
  rw [atTable,product_map,hm]
  rfl

variable [CharP K 2]

theorem injective (n : ℕ) : Function.Injective (detect K n) := by
  have : Nontrivial (Ring K n) :=
    ⟨⟨0,1,fun he => zero_ne_one ((map_zero (detect K n)).symm.trans
      ((congrArg (detect K n) he).trans (map_one _)))⟩⟩
  let := charP_of_injective_algebraMap (algebraMap K (Ring K n)).injective 2
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal K n) x
  have hs := span (project K n) (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha) a
  obtain ⟨g,hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  change detect K n (project K n a) = 0 at hx
  change project K n a = 0
  rw [← hg] at hx ⊢
  have hrel : Finsupp.linearCombination K (atTable (test K n)) g = 0 := by
    rw [Finsupp.linearCombination_apply]
    simpa only [Finsupp.sum,map_sum,map_smul,detect_table] using hx
  have hg0 := (linearIndependent_iff.mp (independent K n)) g hrel
  rw [hg0,Finsupp.sum_zero_index]

theorem prime (n : ℕ) : (ideal K n).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp ((injective K n).isDomain (detect K n))

end
end PhaseTwo.ManuscriptLate.LinearCone
