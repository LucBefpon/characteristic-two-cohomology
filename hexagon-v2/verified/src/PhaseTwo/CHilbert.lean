import PhaseTwo.CGraded
import PhaseTwo.MultiplicityKrull
import CharTwo.LocalAffineDimension

/-!
# Local lengths and the Hilbert–Samuel polynomials in Theorem C

At any two corresponding marks, the polynomial for the Lie closure
is bounded above by that for the group closure for large exponents.
In fact the length inequality holds at every order. The two polynomials
have equal degree and equal normalized leading coefficient.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Symbol
open Orbit _root_.PhaseTwo.Span Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag}

open Polynomial

theorem theoremC_hilbert {red : G.Reductive} {x x₀ : Null G}
    {c : GroupCoord red x →ₐ[K] K} {Lx : Coord x.property →ₐ[K] K}
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) :
    let m := RingHom.ker c
    let n := RingHom.ker Lx
    letI : m.IsPrime := RingHom.ker_isPrime _
    letI : n.IsPrime := RingHom.ker_isPrime _
    (∀ q, localLength n q ≤ localLength m q ∧ localLength m q ≠ ⊤) ∧
    ∃ (d e : ℕ) (p r : ℚ[X]),
      IsLengthPolynomial m p ∧ IsLengthPolynomial n r ∧
      ringKrullDim (Localization.AtPrime m) = ↑d ∧
      ringKrullDim (Localization.AtPrime n) = ↑d ∧
      p.natDegree = d ∧ r.natDegree = d ∧
      0 < e ∧ (d.factorial : ℚ) * p.leadingCoeff = (e : ℚ) ∧
      (d.factorial : ℚ) * r.leadingCoeff = (e : ℚ) ∧
      multiplicity K m = e ∧ multiplicity K n = e := by
  let := group_finite red x
  let := lie_finite red x
  let := group_domain red x
  let := coord_domain red x
  let m := RingHom.ker c
  let n := RingHom.ker Lx
  let : m.IsMaximal := RingHom.ker_isMaximal_of_surjective c
    (fun a => ⟨algebraMap K _ a,c.commutes a⟩)
  let : n.IsMaximal := RingHom.ker_isMaximal_of_surjective Lx
    (fun a => ⟨algebraMap K _ a,Lx.commutes a⟩)
  have hm := point_rational c
  have hn := point_rational Lx
  constructor
  · obtain ⟨_,_,_,_,_,_,hle⟩ := theoremC_graded h₀ hl
    intro q
    exact ⟨by rw [localLength_eq,localLength_eq]; exact hle q,hm.localLength_finite q⟩
  obtain ⟨p,hp,_⟩ := hm.local_polynomial
  obtain ⟨r,hr,_⟩ := hn.local_polynomial
  obtain ⟨hpd,hpm,hpe⟩ := hm.hilbert_samuel hp
  obtain ⟨hrd,_,hre⟩ := hn.hilbert_samuel hr
  obtain ⟨_,⟨f⟩⟩ := G.scheme_pair_exists red
  obtain ⟨d⟩ := f.has_data red
  have hd : ringKrullDim (Localization.AtPrime n) = ringKrullDim (Localization.AtPrime m) :=
    (Local.closed_point_dim K n).trans ((Interval.pair_dimension red d x).trans
      (Local.closed_point_dim K m).symm)
  have he : r.natDegree = p.natDegree :=
    Nat.cast_injective (R := WithBot ℕ∞) (hrd.symm.trans (hd.trans hpd))
  have hmul := (Slice.comparison h₀ hl).samuel
  rw [he,← hmul] at hre
  exact ⟨p.natDegree,multiplicity K m,p,r,hp,hr,hpd,hd.trans hpd,rfl,he,hpm,hpe,hre,rfl,hmul.symm⟩

end
end PhaseTwo
