import CharTwo.LocalChart
import CharTwo.LocalCohomology

/-!
# The local cochain interpretation of the point filtration
-/
namespace CharTwo.Local
noncomputable section

abbrev commRingAt {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] :
    CommRing (Localization.AtPrime p) := inferInstance

abbrev algebraAt {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] :
    Algebra R (Localization.AtPrime p) := inferInstance

abbrev algebraBaseAt (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R]
    (p : Ideal R) [p.IsPrime] : Algebra K (Localization.AtPrime p) := inferInstance

abbrev towerAt (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R]
    (p : Ideal R) [p.IsPrime] : IsScalarTower K R (Localization.AtPrime p) := inferInstance

abbrev atPrime {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] :
    IsLocalization p.primeCompl (Localization.AtPrime p) := inferInstance

variable {ι K : Type} [Field K] [CharP K 2] {D : Differential K (Q ι K)}
    {x : ι → K} (hx : Vertex.ZeroOf D x)

/-- The point localization of the polynomial cochain ring. -/
abbrev PointCochains (x : ι → K) := Localization.AtPrime (cochainIdeal x)

/-- Extended cochain ideal at the point. -/
def extendedIdeal (x : ι → K) : Ideal (PointCochains x) :=
  (cochainIdeal x).map (algebraMap (Q ι K) (PointCochains x))

def pointDifferential (D : Differential K (Q ι K)) (x : ι → K) :
    Differential K (PointCochains x) :=
  Fractions.localized D (cochainIdeal x) (PointCochains x)

omit [CharP K 2] in
theorem point_on_cycles (z : D.cycles) :
    D.cls z ∈ Vertex.pointIdeal hx ↔ z.val ∈ cochainIdeal x := Iff.rfl

local instance : CommRing (Vertex.PointLocal hx) :=
  commRingAt (R := D.H) (Vertex.pointIdeal hx)

local instance : Algebra D.H (Vertex.PointLocal hx) :=
  algebraAt (R := D.H) (Vertex.pointIdeal hx)

local instance : Algebra K (Vertex.PointLocal hx) :=
  algebraBaseAt K (R := D.H) (Vertex.pointIdeal hx)

local instance : IsScalarTower K D.H (Vertex.PointLocal hx) :=
  towerAt K (R := D.H) (Vertex.pointIdeal hx)

local instance : IsLocalization (R := D.H) (Vertex.pointIdeal hx).primeCompl (Vertex.PointLocal hx) :=
  atPrime (R := D.H) (Vertex.pointIdeal hx)

/-- The local ring of cohomology is the cohomology of the localized
polynomial ring. -/
def pointCohom : Vertex.PointLocal hx ≃ₐ[K] (pointDifferential D x).H :=
  Fractions.cohomEquiv D (cochainIdeal x) (PointCochains x) (Vertex.pointIdeal hx)
    (point_on_cycles hx) (Vertex.PointLocal hx)

/-- Exactly the classes with local cycle representatives in the
specified power of the cochain maximal ideal. -/
theorem point_order (n : ℕ) (z : Vertex.PointLocal hx) :
    z ∈ pointFiltration hx n ↔
      ∃ a : (pointDifferential D x).cycles, a.val ∈ extendedIdeal x ^ n ∧
        (pointDifferential D x).cls a = pointCohom hx z := by
  exact (Fractions.cohom_order D (cochainIdeal x) (PointCochains x) (Vertex.pointIdeal hx)
    (point_on_cycles hx) (Vertex.PointLocal hx) n z).trans
      (mem_L (pointDifferential D x) (extendedIdeal x))

end
end CharTwo.Local
