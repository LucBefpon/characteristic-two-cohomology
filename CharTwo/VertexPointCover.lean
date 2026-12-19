import CharTwo.VertexCharacters

/-!
# From the closed-point local rings to reduced charts

The localization at a square coordinate is reduced if its closed-point
local rings are reduced. The proof uses annihilators and the Jacobson
theorem directly on the cohomology algebra.
-/

noncomputable section
namespace CharTwo.Vertex

set_option autoImplicit false

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- The annihilator ideal of one element. -/
def ann (a : R) : Ideal R where
  carrier := {x | x * a = 0}
  add_mem' := fun hx hy => by rw [Set.mem_ofPred_eq,add_mul,hx,hy,add_zero]
  zero_mem' := zero_mul _
  smul_mem' x _ hy := by rw [Set.mem_ofPred_eq,smul_eq_mul,mul_assoc,hy,mul_zero]

theorem away_vanishes [IsJacobsonRing R] (r a : R) [IsLocalization.Away r S]
    (h : ∀ (M : Ideal R) [M.IsMaximal], r ∉ M →
      algebraMap R (Localization.AtPrime M) a = 0) :
    algebraMap R S a = 0 := by
  have hr : r ∈ (ann a).radical := by
    rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
    rintro M ⟨hle,hmax⟩
    by_contra hn
    obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl
      (Localization.AtPrime M) a).mp (h M hn)
    exact m.property (hle hm)
  obtain ⟨n,hn⟩ := hr
  change r ^ n * a = 0 at hn
  have hu : IsUnit (algebraMap R S r) := IsLocalization.Away.algebraMap_isUnit r
  apply (hu.pow n).mul_right_eq_zero.mp
  rw [← map_pow,← map_mul,hn,map_zero]

theorem away_reduced [IsJacobsonRing R] (r : R) [IsLocalization.Away r S]
    (h : ∀ (M : Ideal R) [M.IsMaximal], r ∉ M → IsReduced (Localization.AtPrime M)) :
    IsReduced S := by
  constructor
  intro x hx
  obtain ⟨n,a,he⟩ := IsLocalization.Away.surj r x
  have hu : IsUnit (algebraMap R S r) := IsLocalization.Away.algebraMap_isUnit r
  apply (hu.pow n).mul_left_eq_zero.mp
  rw [he]
  apply away_vanishes r
  intro M _ hr
  let T := Localization.AtPrime M
  let hred := h M hr
  have u : IsUnit (algebraMap R T r) :=
    IsLocalization.map_units T (⟨r,hr⟩ : M.primeCompl)
  let f : S →+* T := IsLocalization.Away.lift r u
  have ha : IsNilpotent (algebraMap R S a) := by
    obtain ⟨k,hk⟩ := hx
    exact ⟨k,by rw [← he,mul_pow,hk,zero_mul]⟩
  have hz := (ha.map f).eq_zero
  exact (IsLocalization.Away.lift_eq (S := S) r u a).symm.trans hz

end

variable {ι K : Type} [Field K] [CharP K 2] [IsAlgClosed K] [Finite ι]
    {D : Differential K (Poly ι K)}

/-- Local reducedness away from the origin, in terms of rational points of
the square-zero locus, suffices for all square-coordinate localizations. -/
theorem reduced_charts_of_points
    (h : ∀ (x : ι → K) (hx : ZeroOf D x), x ≠ 0 → IsReduced (PointLocal hx))
    (i : ι) : IsReduced (Local D {i}) := by
  let := D.cohomology_finiteType
  let := isJacobsonRing_of_finiteType (A := K) (B := D.H)
  change IsReduced (Localization.Away (∏ j ∈ ({i} : Finset ι), squareClass D j))
  rw [Finset.prod_singleton]
  apply away_reduced (squareClass D i)
  intro M _ hi
  obtain ⟨x,hx,he⟩ := maximal_point (D := D) M
  subst M
  apply h x hx
  intro hz
  apply hi
  rw [mem_pointIdeal,pointEval_squareClass,hz]
  exact zero_pow (by decide : 2 ≠ 0)

end CharTwo.Vertex
