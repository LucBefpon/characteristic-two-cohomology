import PhaseTwo.LineFieldSquare
import PhaseTwo.LineFieldTangent

/-! # The exact field-of-definition test for a single integrated line -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

def coefficient (b : G.Involutions) (n : ℕ) : K := (ray x (forward red b)).coeff (n*2)

theorem overfield_squares :
    (∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ) ↔
      ∀ b, ∃ q : L[X], q^2 = (ray x (forward red b)).map (algebraMap K L) := by
  let u := mapAlgHom (Algebra.ofId K L)
  let p := u.comp (ray x)
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  have he : (G.scalarCone_extends L red.smooth).point (ray (extendNull red L x)) = p :=
    AlgHom.ext fun b => (ray_map red L x b).symm
  rw [canonical_partner_iff]
  change _ ↔ ∀ b, ∃ q : L[X], q^2 = p (forward red b)
  rw [← group_exists]
  constructor
  · rintro ⟨q,h,_⟩
    have hp := (paired_base red L _ _).mp h
    rw [he] at hp
    exact ⟨_,hp,fun _ e => e.right hp⟩
  rintro ⟨q,h,_⟩
  let w := FieldTest.lift (G.scalarI_extends L) q
  have e : (G.scalarI_extends L).point w = q :=
    (FieldTest.points (G.scalarI_extends L)).symm_apply_apply q
  have hw : Paired (red.extendField L) (ray (extendNull red L x)) w :=
    (paired_base red L _ _).mpr (by rw [he,e]; exact h)
  exact ⟨w,hw,fun _ e => e.right hw⟩

theorem overfield_coefficients :
    (∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ) ↔
      ∀ b n, ∃ c : L, c^2 = algebraMap K L (coefficient red x b n) := by
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  have h := (overfield_squares red x M).mp
    (canonical_closed (red.extendField M) (extendNull red M x))
  rw [overfield_squares]
  apply forall_congr'
  intro b
  obtain ⟨q,hq⟩ := h b
  have he : q^2 = ((ray x (forward red b)).map (algebraMap K L)).map (algebraMap L M) := by
    rw [hq,Polynomial.map_map]
    rfl
  simpa only [coeff_map,coefficient] using square_descends M he

theorem exists_iff :
    (∃! φ, Canonical red x φ) ↔ ∀ b n, ∃ c : K, c^2 = coefficient red x b n := by
  let M := AlgebraicClosure K
  have h := (overfield_squares red x M).mp
    (canonical_closed (red.extendField M) (extendNull red M x))
  rw [canonical_squares]
  exact forall_congr' fun b => square_descends M (h b).choose_spec

theorem exists_of_squares (hs : ∀ a : K, ∃ t : L, t^2 = algebraMap K L a) :
    ∃! ψ, Canonical (red.extendField L) (extendNull red L x) ψ :=
  (overfield_coefficients red x L).mpr fun _ _ => hs _

theorem exists_perfect [PerfectRing K 2] : ∃! φ, Canonical red x φ :=
  (exists_iff red x).mpr fun _ _ => PerfectRing.bijective_frobenius.surjective _

theorem odd_vanishes (b : G.Involutions) (n : ℕ) :
    (ray x (forward red b)).coeff (n*2+1) = 0 := by
  let M := AlgebraicClosure K
  obtain ⟨q,hq⟩ := (overfield_squares red x M).mp
    (canonical_closed (red.extendField M) (extendNull red M x)) b
  apply (algebraMap K M).injective
  rw [← coeff_map,← hq,coeff_odd,map_zero]

end
end PhaseTwo.LineField
