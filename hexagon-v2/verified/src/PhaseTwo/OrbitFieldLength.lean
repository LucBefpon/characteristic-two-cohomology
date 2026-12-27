import PhaseTwo.OrbitFieldLengthMarks
import PhaseTwo.OrbitFieldLengthLocal
import PhaseTwo.CHilbert

/-! # Numerical local comparison at all paired rational points of orbit-closure forms -/

namespace PhaseTwo.OrbitFieldLength
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x) {p : (G.Cone ⧸ I) →ₐ[K] K} {q : (G.Involutions ⧸ J) →ₐ[K] K}
    (h : Paired red (p.comp (Ideal.Quotient.mkₐ K I)) (q.comp (Ideal.Quotient.mkₐ K J)))
open Multiplicity OrbitRank Polynomial
include f h


theorem tangent :
    Module.finrank K (tangentSpace q) = Module.finrank K (tangentSpace p) := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := group_finite (red.extendField L) x
  let := lie_finite (red.extendField L) x
  obtain ⟨_,h₀,hl⟩ := marks f h
  let i := f.group.presentation.scalar_quotient
  let j := f.cone.presentation.scalar_quotient
  exact (tangent_base i q).trans ((Slice.comparison h₀ hl).dimension.trans (tangent_base j p).symm)

/-- All length inequalities and the two Hilbert–Samuel polynomials come
from the very same marked geometric comparison. No perfection or
algebraicity assumption is required on the extension. -/
theorem hilbert :
    let m := RingHom.ker q
    let n := RingHom.ker p
    letI : m.IsPrime := RingHom.ker_isPrime _
    letI : n.IsPrime := RingHom.ker_isPrime _
    (∀ t, localLength n t ≤ localLength m t ∧ localLength m t ≠ ⊤) ∧
    ∃ (d e : ℕ) (a b : ℚ[X]),
      IsLengthPolynomial m a ∧ IsLengthPolynomial n b ∧
      ringKrullDim (Localization.AtPrime m) = ↑d ∧
      ringKrullDim (Localization.AtPrime n) = ↑d ∧
      a.natDegree = d ∧ b.natDegree = d ∧
      0 < e ∧ (d.factorial : ℚ) * a.leadingCoeff = (e : ℚ) ∧
      (d.factorial : ℚ) * b.leadingCoeff = (e : ℚ) ∧
      multiplicity K m = e ∧ multiplicity K n = e := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := group_finite (red.extendField L) x
  let := lie_finite (red.extendField L) x
  obtain ⟨_,h₀,hl⟩ := marks f h
  let i := f.group.presentation.scalar_quotient
  let j := f.cone.presentation.scalar_quotient
  obtain ⟨hle,d,e,a,b,ha,hb,hm,hn,hda,hdb,he,hca,hcb,hem,hen⟩ := theoremC_hilbert h₀ hl
  constructor
  · intro t
    rw [local_base i q,local_base j p]
    exact hle t
  exact ⟨d,e,a,b,(polynomial_base i q a).mpr ha,(polynomial_base j p b).mpr hb,
    (dimension_base i q).trans hm,(dimension_base j p).trans hn,
    hda,hdb,he,hca,hcb,(multiplicity_base i q).trans hem,(multiplicity_base j p).trans hen⟩

theorem local_invariants :
    let m := RingHom.ker q
    let n := RingHom.ker p
    letI : m.IsPrime := RingHom.ker_isPrime _
    letI : n.IsPrime := RingHom.ker_isPrime _
    Module.finrank K (tangentSpace q) = Module.finrank K (tangentSpace p) ∧
    ringKrullDim (Localization.AtPrime m) = ringKrullDim (Localization.AtPrime n) ∧
    multiplicity K m = multiplicity K n := by
  obtain ⟨_,_,_,_,_,_,_,hm,hn,_,_,_,_,_,he,hf⟩ := hilbert f h
  exact ⟨tangent f h,hm.trans hn.symm,he.trans hf.symm⟩

end
end PhaseTwo.OrbitFieldLength
