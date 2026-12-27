import PhaseTwo.CanonicalRationalIntrinsic
import PhaseTwo.CanonicalFixed

/-! # Geometric actions from a fixed generator over a separating extension -/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}
variable {L S : Type} [Field L] [Algebra K L] [CommRing S] [Algebra L S]
    {e : R →+* S} {V : IndexedAlgebra L S ℤ} {Y : (G.extendField L).AlgebraAction S}
    {z : Omega V D p} {Z : G.Representation (Omega U D j)}
variable {h : Scalar.Extends K L e} {W : G.Representation (sections U D)}
    {W' : (G.extendField L).Representation (sections V D)}
variable [CharP L 2] [IsNoetherianRing R] (c : Compatible h U V) (J : Internal V)

def Compatible.PieceMatches (hY : Graded V Y) (Z : G.Representation (Omega U D j)) : Prop :=
  ∀ (g : (G.extendField L).Point L) x,
    c.omegaChange J D j (Z.onTest L (G.restrictPoint L L g) x) =
      hY.omegaAction D j g (c.omegaChange J D j x)

theorem Compatible.geometric_all [Nontrivial S] (I : Internal U) (hY : Graded V Y)
    (sep : (G.extendField L).separating) (hv : hY.FixedGenerator D p)
    (hc : ∀ x ∈ V.space 0, ∃ t : L, x = t • (1 : S))
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (hs : ∀ i (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i) :
    (∃! W : G.Representation (sections U D), c.Matches J hY W) ∧
      ∀ j, ∃! Z : G.Representation (Omega U D j), c.PieceMatches J hY Z := by
  obtain ⟨z,hz,hg⟩ := hv
  obtain ⟨v,hv,hz'⟩ := c.generator_exists J hz hc
  have hg' := fixed_of_generator hY hz hg hc (c.omegaUp J v)
  exact ⟨c.sections_geometric J sep I hY hz' hg' he,
    fun j => c.omega_geometric J sep hY hv hz' hg' (sub_add_cancel j p) he (hs _)⟩

end PhaseTwo.CanonicalField
