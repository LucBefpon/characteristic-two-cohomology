import CharTwo.LocalCongruence
import CharTwo.LocalTranslate
import CharTwo.LocalGradeEquiv

/-!
# Local comparison at an arbitrary point

The chart records the exact coordinate change and its value at zero.
It can include a linear splitting of the tangent space in addition
to the translation. The conclusions are stated on the actual point
localization of the original polynomial cohomology.
-/

namespace CharTwo.Local
noncomputable section
open MvPolynomial Symbol

variable {ι κ K : Type} [Field K] {D : Differential K (Q ι K)}
    {x : ι → K} (hx : Vertex.ZeroOf D x) (P : Split κ K)

/-- The ideal of cochains vanishing at the chosen point. -/
def cochainIdeal (x : ι → K) : Ideal (Q ι K) := RingHom.ker (aeval x)

instance (x : ι → K) : (cochainIdeal x).IsPrime := RingHom.ker_isPrime (aeval x)

/-- The first positive order on cohomology cuts out exactly the
given point. -/
theorem pointIdeal_eq : Vertex.pointIdeal hx = L D (cochainIdeal x) 1 := by
  ext a
  rw [Vertex.mem_pointIdeal, mem_L, pow_one]
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := D.cls_surjective a
    exact ⟨z, h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz

abbrev pointFiltration := loc (R := D.H) (L D (cochainIdeal x)) (Vertex.pointIdeal hx)

abbrev PointGr := Split.gradedLoc (R := D.H) (L D (cochainIdeal x)) (Vertex.pointIdeal hx)

/-- A centered chart on the differential algebra. -/
structure Chart (hx : Vertex.ZeroOf D x) (P : Split κ K) where
  u : ChainEquiv D P.D
  point : ∀ a, aeval (0 : κ → K) (u.e a) = aeval x a

/-- Translation alone always gives a chart at a zero of a quadratic
differential. -/
def centeredChart [CharP K 2] (h : Vertex.Quadratic D) : Chart hx (centered h hx) where
  u := ⟨coordinateChange x, centered_chain h hx⟩
  point := translate_origin x

namespace Chart
variable {hx P} (C : Chart hx P)

theorem cochain_iff (a : Q ι K) :
    a ∈ cochainIdeal x ↔ C.u.e a ∈ origin κ K := by
  rw [cochainIdeal, origin, RingHom.mem_ker, RingHom.mem_ker, ← C.point,
    aeval_zero, Algebra.algebraMap_self_apply]

theorem class_iff (a : D.H) : a ∈ Vertex.pointIdeal hx ↔ C.u.cohomology a ∈ P.pointIdeal := by
  rw [pointIdeal_eq, P.pointIdeal_eq]
  exact C.u.class_order_iff (cochainIdeal x) (origin κ K) C.cochain_iff 1 a

def atPointEquiv : Vertex.PointLocal hx ≃ₐ[K] P.AtPoint :=
  localEquiv (A := D.H) (B := P.D.H) C.u.cohomology _ _ C.class_iff

include C

theorem dim_eq : ringKrullDim (Vertex.PointLocal hx) = ringKrullDim P.AtPoint :=
  ringKrullDim_eq_of_ringEquiv C.atPointEquiv.toRingEquiv

variable [CharP K 2] [Finite κ]


theorem local_bound : ringKrullDim (Vertex.PointLocal hx) ≤ ringKrullDim P.E₂ :=
  C.dim_eq.le.trans P.local_bound

variable [IsDomain P.E₂] (d : ℕ) (h₂ : ringKrullDim P.E₂ < ↑(d+1))
    (hpt : ↑d ≤ ringKrullDim (Vertex.PointLocal hx))
include h₂ hpt

theorem local_domain : IsDomain (Vertex.PointLocal hx) := by
  let := P.local_domain d h₂ (hpt.trans C.dim_eq.le)
  exact C.atPointEquiv.injective.isDomain _

set_option maxHeartbeats 250000 in
theorem local_graded :
    GradedAt (A := D.H) (K := K) (L D (cochainIdeal x)) (Vertex.pointIdeal hx) P.InDegree := by
  exact C.u.transport (cochainIdeal x) (origin κ K) C.cochain_iff
    (Vertex.pointIdeal hx) (pointIdeal_eq hx) (Vertex.pointIdeal_maximal hx) P.InDegree
    (P.graded_global d h₂ (hpt.trans C.dim_eq.le))

end Chart
end
end CharTwo.Local
