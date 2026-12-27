import PhaseTwo.CanonicalRationalTotal
import PhaseTwo.CanonicalDual

/-!
# The intrinsic comparison on the actual dual of local cohomology

The action over a separating extension characterizes both the coaction
on each piece and that on the full direct sum. The tests use only scalar
extension in local cohomology and duality.
-/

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

theorem Compatible.omegaChange_mul (a : i+p = j) (w : Omega U D p) (b : U.space i) :
    ∃ d : V.space i, d.val = e b.val ∧
      c.omegaChange J D j ((1 : L) ⊗ₜ[K] omegaMulTo b a w) =
        omegaMulTo d a (c.omegaUp J w) := by
  subst j
  refine ⟨c.element b,rfl,?_⟩
  change c.omegaChange J D (i+p) ((1 : L) ⊗ₜ[K] omegaMul b w) = omegaMul _ _
  rw [c.omegaChange_tmul,one_smul,c.omegaUp_mul]

theorem Compatible.decode_omegaChange (hw : Generates w) (hz : Generates (c.omegaUp J w))
    (a : i+p = j) (x : L ⊗[K] Omega U D j) :
    decode hz a (c.omegaChange J D j x) = h.equiv ((decode hw a).baseChange L x) :=
  decode_change h hw hz a _ (c.omegaChange_mul J a w) x

theorem Compatible.omega_coaction (hw : Generates w) (hz : Generates (c.omegaUp J w))
    (a : i+p = j) {Z' : (G.extendField L).Representation (Omega V D j)}
    (hZ : Z.Intertwines X.rep (decode hw a)) (hZ' : Z'.Intertwines Y.rep (decode hz a))
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) (x : L ⊗[K] Omega U D j) :
    Z'.coact (c.omegaChange J D j x) = coactChange Z (c.omegaChange J D j) x :=
  geometric_coaction h hw hz a hZ hZ' he _ (c.decode_omegaChange J hw hz a) x

theorem Compatible.omega_geometric (sep : (G.extendField L).separating)
    (hY : Graded V Y) (hw : Generates w) (hz : Generates (c.omegaUp J w))
    (hg : ∀ g, hY.omegaAction D p g (c.omegaUp J w) = c.omegaUp J w) (a : i+p = j)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (hs : ∀ (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i) :
    ∃! Z : G.Representation (Omega U D j),
      ∀ (g : (G.extendField L).Point L) x,
        c.omegaChange J D j (Z.onTest L (G.restrictPoint L L g) x) =
          hY.omegaAction D j g (c.omegaChange J D j x) :=
  geometric_piece sep h hY hw hz hg a he hs _ (c.omegaChange_mul J a w)

theorem Compatible.sections_component (I : Internal U) (hw : Generates w)
    (hz : Generates (c.omegaUp J w)) (j : ℤ) (x : L ⊗[K] sections U D) :
    (sectionsChange h I J hw hz x).val j =
      c.omegaChange J D j ((sectionEval U D j).baseChange L x) :=
  sectionsChange_component c I J hw hz (sub_add_cancel j p) _
    (c.omegaChange_mul J (sub_add_cancel j p) w) x

end PhaseTwo.CanonicalField
