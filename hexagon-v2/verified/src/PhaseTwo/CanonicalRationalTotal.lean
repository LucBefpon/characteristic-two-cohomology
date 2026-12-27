import PhaseTwo.CanonicalRationalSections

/-!
# Geometric equivariance on all sections

Agreement with the component actions after one separating extension
characterizes the rational representation on the entire direct sum.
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

theorem sections_coaction (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V)
    (hw : Generates w) (hz : Generates z)
    (hW : W.Intertwines X.rep (hw.sectionsEquiv I).symm.toLinearMap)
    (hW' : W'.Intertwines Y.rep (hz.sectionsEquiv J).symm.toLinearMap)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (x : L ⊗[K] sections U D) :
    W'.coact (sectionsChange h I J hw hz x) =
      coactChange (N := ↥(sections V D)) W (sectionsChange h I J hw hz).toLinearMap x := by
  apply tensor_injective (A := L ⊗[K] A) (M := ↥(sections V D)) (N := S)
    (hz.sectionsEquiv J).symm.toLinearMap (hz.sectionsEquiv J).symm.injective
  rw [← hW',LinearEquiv.coe_coe,sectionsChange_decode,ring_coactChange h he]
  have hn := coactChange_natural (K := K) (L := L) (A := A) (G := G)
    (W := W) (W' := X.rep) (f := (hw.sectionsEquiv I).symm.toLinearMap)
    (M := ↥(sections U D)) (M' := R) (N := ↥(sections V D))
    (N' := S) (r := (hz.sectionsEquiv J).symm.toLinearMap)
    (T := (sectionsChange h I J hw hz).toLinearMap) (T' := h.equiv.toLinearMap)
    hW (fun t => by
      rw [LinearEquiv.coe_coe,LinearEquiv.coe_coe,sectionsChange_decode]
      rfl) x
  exact hn.symm

theorem sections_iff (sep : (G.extendField L).separating)
    (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V) (hY : Graded V Y)
    (hw : Generates w) (hz : Generates z) (hg : ∀ g, hY.omegaAction D p g z = z)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    W.Intertwines X.rep (hw.sectionsEquiv I).symm.toLinearMap ↔
      ∀ (g : (G.extendField L).Point L) (x : L ⊗[K] sections U D) j,
        (sectionsChange h I J hw hz (W.onTest L (G.restrictPoint L L g) x)).val j =
          hY.omegaAction D j g ((sectionsChange h I J hw hz x).val j) := by
  rw [Representation.intertwines_test,ABGeometric.test_iff sep]
  constructor
  · intro hh g x j
    rw [sectionsChange_apply,← hh,ring_actionChange h he,hz.section_action J hY hg,
      sectionsChange_apply]
  intro hh g x
  obtain ⟨g,rfl⟩ := (G.restrictPoint L L).surjective g
  apply h.equiv.injective
  apply (hz.sectionsEquiv J).injective
  apply Subtype.ext
  funext j
  rw [ring_actionChange h he,hz.section_action J hY hg,← sectionsChange_apply,
    ← sectionsChange_apply]
  exact (hh g x j).symm

theorem geometric_sections (sep : (G.extendField L).separating)
    (h : Scalar.Extends K L e) (I : Internal U) (J : Internal V) (hY : Graded V Y)
    (hw : Generates w) (hz : Generates z) (hg : ∀ g, hY.omegaAction D p g z = z)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x)) :
    ∃! W : G.Representation (sections U D),
      ∀ (g : (G.extendField L).Point L) (x : L ⊗[K] sections U D) j,
        (sectionsChange h I J hw hz (W.onTest L (G.restrictPoint L L g) x)).val j =
          hY.omegaAction D j g ((sectionsChange h I J hw hz x).val j) := by
  let d := hw.sectionsEquiv I
  obtain ⟨W,hW⟩ := Representation.induce X.rep d.symm.toLinearMap d.symm.injective
    (fun u x => ⟨d (X.rep.action u (d.symm x)),d.symm_apply_apply _⟩)
  refine ⟨W,(sections_iff sep h I J hY hw hz hg he).mp hW,fun Z hZ => ?_⟩
  have hZ' := (sections_iff sep h I J hY hw hz hg he).mpr hZ
  apply Bar.FiniteGroup.Comodule.ext
  intro x
  apply tensor_injective (A := A) (M := ↥(sections U D)) (N := R) d.symm.toLinearMap d.symm.injective
  exact (hZ' x).symm.trans (hW x)

end PhaseTwo.CanonicalField
