import PhaseTwo.ManuscriptLateIndependence

/-! # The ordinary symplectic rank ideals are prime

The universal matrix maps into the isotropic Gram family. Spanning at
the universal point and independence on the family prove injectivity.
For the top rank this proves reducedness of the two original symplectic
schemes in Theorem 12.6.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
open CharTwo.AffineGroup.Representation

theorem value_map (Z : Matrix (Letter n) (Letter n) R) (w : Word n)
    [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) :
    φ (value Z w) = value (Z.map φ) w := by
  induction w with
  | nil => exact map_one φ
  | cons x l ih =>
    change φ (minor Z x.1 x.2 * value Z l) = minor (Z.map φ) x.1 x.2 * value (Z.map φ) l
    rw [map_mul,ih]
    exact congrArg (· * value (Z.map φ) l) (minor_map _ _ _ φ.toRingHom)

variable (K)
abbrev RankRing (n r : ℕ) := MatPoly (Letter n) K ⧸ rankIdeal K n r
abbrev proj (n r : ℕ) := Ideal.Quotient.mkₐ K (rankIdeal K n r)

variable [CharP K 2]

def frameMap (n r : ℕ) : RankRing K n r →ₐ[K] Family n K :=
  Ideal.Quotient.liftₐ _ (evalMatrix (witness K n r)) (by
    have h : rankIdeal K n r ≤ RingHom.ker (evalMatrix (K := K) (witness K n r)) := by
      rw [rank_test,Symplectic.value,variableMatrix_eval]
      exact witness_equations K n r
    exact fun _ ha => h ha)

theorem frame_product (x : Tableau n r) :
    frameMap K n r (productAt (Symplectic.value (proj K n r)) x) =
      productAt (witness K n r) x := by
  have hm : (Symplectic.value (proj K n r)).map (frameMap K n r) = witness K n r :=
    Matrix.ext fun i j => evalMatrix_X (K := K) (witness K n r) i j
  rw [productAt,value_map,hm]
  rfl

theorem frame_injective (n r : ℕ) : Function.Injective (frameMap K n r) := by
  have : Nontrivial (RankRing K n r) :=
    ⟨⟨0,1,fun he => zero_ne_one ((map_zero (frameMap K n r)).symm.trans
      ((congrArg (frameMap K n r) he).trans (map_one _)))⟩⟩
  let := charP_of_injective_algebraMap (algebraMap K (RankRing K n r)).injective 2
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (rankIdeal K n r) x
  have hs := polynomial_span (proj K n r) (r := r)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha) a
  obtain ⟨g,hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  change frameMap K n r (proj K n r a) = 0 at hx
  change proj K n r a = 0
  rw [← hg] at hx ⊢
  have hrel : Finsupp.linearCombination K (productAt (r := r) (witness K n r)) g = 0 := by
    rw [Finsupp.linearCombination_apply]
    simpa only [Finsupp.sum,map_sum,map_smul,frame_product] using hx
  have hg0 := (linearIndependent_iff.mp (independent K n r)) g hrel
  rw [hg0,Finsupp.sum_zero_index]

theorem ordinary_domain (n r : ℕ) : IsDomain (RankRing K n r) :=
  (frame_injective K n r).isDomain (frameMap K n r)

theorem ordinary_prime (n r : ℕ) : (rankIdeal K n r).IsPrime :=
  (Ideal.Quotient.isDomain_iff_prime _).mp (ordinary_domain K n r)

theorem symmetric_reduced (n : ℕ) :
    IsReduced (MatPoly (Letter n) K ⧸ Symplectic.symmetricIdeal (sympJ K n)) := by
  rw [← redundant]
  let := ordinary_domain K n n
  exact inferInstanceAs (IsReduced (RankRing K n n))

theorem standard_reduced (n : ℕ) :
    IsReduced (MatPoly (Letter n) K ⧸ Symplectic.lieIdeal (sympJ K n)) ∧
    IsReduced (MatPoly (Letter n) K ⧸ Symplectic.groupIdeal (sympJ K n)) :=
  ⟨(Symplectic.standard_reduced_iff K n).1.mpr (symmetric_reduced K n),
    (Symplectic.standard_reduced_iff K n).2.mpr (symmetric_reduced K n)⟩

end
end PhaseTwo.ManuscriptLate.Minors
