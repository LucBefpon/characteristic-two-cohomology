import PhaseTwo.CanonicalRationalCoaction

/-!
# A geometric test for the canonical piece

The unique coaction making inverse multiplication equivariant is exactly the
one matching the dual local-cohomology action over any separating extension.
These tests do not refer to the action on ground-field points.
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

theorem unique_piece (hw : Generates w) (a : i+p = j)
    (hs : ∀ (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i) :
    ∃! W : G.Representation (Omega U D j), W.Intertwines X.rep (decode hw a) := by
  obtain ⟨W,hW⟩ := Representation.induce X.rep (decode hw a) (decode_injective hw a)
    (fun u x => ⟨hw.equivTo i j a ⟨_,hs u ((hw.equivTo i j a).symm x)⟩,decode_apply hw a _⟩)
  refine ⟨W,hW,fun W' hW' => ?_⟩
  apply Bar.FiniteGroup.Comodule.ext
  intro x
  apply tensor_injective (decode hw a) (decode_injective hw _)
  exact (hW' x).symm.trans (hW x)

theorem geometric_iff (sep : (G.extendField L).separating)
    (h : Scalar.Extends K L e) (hY : Graded V Y)
    (hw : Generates w) (hz : Generates z) (hg : ∀ g, hY.omegaAction D p g z = z)
    (a : i+p = j) (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (T : L ⊗[K] Omega U D j →ₗ[L] Omega V D j)
    (ht : ∀ x, decode hz a (T x) = h.equiv ((decode hw a).baseChange L x)) :
    Z.Intertwines X.rep (decode hw a) ↔
      ∀ (g : (G.extendField L).Point L) x,
        T (Z.onTest L (G.restrictPoint L L g) x) = hY.omegaAction D j g (T x) := by
  refine ⟨fun hZ => geometric_action h hY hw hz hg a hZ (ring_actionChange h he) T ht, ?_⟩
  intro hZ
  rw [Representation.intertwines_test,ABGeometric.test_iff sep]
  intro g x
  obtain ⟨g,rfl⟩ := (G.restrictPoint L L).surjective g
  apply h.equiv.injective
  rw [ring_actionChange h he,← ht,← ht,hZ,decode_action hY hz hg]

theorem geometric_piece (sep : (G.extendField L).separating)
    (h : Scalar.Extends K L e) (hY : Graded V Y)
    (hw : Generates w) (hz : Generates z) (hg : ∀ g, hY.omegaAction D p g z = z)
    (a : i+p = j) (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (hs : ∀ (u : G.Dual) (b : U.space i), X.rep.action u b.val ∈ U.space i)
    (T : L ⊗[K] Omega U D j →ₗ[L] Omega V D j)
    (ht : ∀ b : U.space i, ∃ c : V.space i,
      c.val = e b.val ∧ T ((1 : L) ⊗ₜ[K] omegaMulTo b a w) = omegaMulTo c a z) :
    ∃! W : G.Representation (Omega U D j),
      ∀ (g : (G.extendField L).Point L) x,
        T (W.onTest L (G.restrictPoint L L g) x) = hY.omegaAction D j g (T x) := by
  have hd := decode_change h hw hz a T ht
  obtain ⟨W,hW,hu⟩ := unique_piece hw a hs
  refine ⟨W,(geometric_iff sep h hY hw hz hg a he T hd).mp hW,fun W' hW' => ?_⟩
  exact hu W' ((geometric_iff sep h hY hw hz hg a he T hd).mpr hW')

end PhaseTwo.CanonicalField
