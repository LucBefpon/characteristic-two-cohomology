import CharTwo.SymbolBiOrderComparison
import CharTwo.SymbolBiOrderQuotient

/-! # The simultaneous order and height subquotient as induced sections -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open BiOrder

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def Expansion.jointRow {d : F.Data} (e : d.Expansion) (m q : ℤ) : Finset d.Λ :=
  (e.row m).filter (fun i => d.degree i.val = q)

def Expansion.aboveRow {d : F.Data} (e : d.Expansion) (m q : ℤ) : Finset d.Λ :=
  (e.row m).filter (fun i => q ≤ d.degree i.val)

theorem Expansion.mem_jointRow {d : F.Data} (e : d.Expansion) {m q : ℤ} {i : d.Λ} :
    i ∈ e.jointRow m q ↔ d.height i.val = m ∧ d.degree i.val = q := by
  rw [jointRow,Finset.mem_filter,e.mem_row]

theorem Expansion.mem_aboveRow {d : F.Data} (e : d.Expansion) {m q : ℤ} {i : d.Λ} :
    i ∈ e.aboveRow m q ↔ d.height i.val = m ∧ q ≤ d.degree i.val := by
  rw [aboveRow,Finset.mem_filter,e.mem_row]

section
variable [Infinite K]

theorem support_joint (e : d.Expansion) (m q : ℤ) :
    d.sectionSupport (e.jointRow m q) = d.sectionPiece d.height m ⊓ d.sectionPiece d.degree q := by
  ext z
  rw [Submodule.mem_inf,d.mem_sectionSupport,d.mem_sectionPiece,d.mem_sectionPiece]
  constructor
  · intro h
    exact ⟨fun i hi => h i (fun he => hi (e.mem_jointRow.mp he).1),
      fun i hi => h i (fun he => hi (e.mem_jointRow.mp he).2)⟩
  · rintro ⟨h,k⟩ i hi
    by_cases he : d.height i.val = m
    · exact k i (fun e' => hi (e.mem_jointRow.mpr ⟨he,e'⟩))
    · exact h i he

namespace HeightIso
variable {d} {X : G.AlgebraAction B} (e : d.HeightIso X)

theorem sectionsAt_piece (P : Submodule K B) (m q : ℤ)
    (he : ∀ z, e.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X P z)
    (x : (d.heightFiltration X).stepQuotient m) :
    e.sectionsAt m x ∈ d.sectionPiece d.degree q ↔
      x ∈ (d.heightFiltration X).stepImage P m :=
  (e.direct_induced P d.degree q he _).trans ((d.heightFiltration X).stepPart_single P m x)

theorem sectionsAt_joint (hex : d.Expansion) (P : Submodule K B) (m q : ℤ)
    (he : ∀ z, e.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X P z) :
    ((d.heightFiltration X).stepImage P m).map (e.sectionsAt m) =
      d.sectionSupport (hex.jointRow m q) := by
  rw [d.support_joint,← e.sectionsAt_range]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(e.sectionsAt_piece P m q he x).mpr hx⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,(e.sectionsAt_piece P m q he x).mp hx,rfl⟩

def degreeEquiv (hex : d.Expansion) (P : Submodule K B) (m q : ℤ)
    (he : ∀ z, e.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X P z) :
    (d.heightFiltration X).stepImage P m ≃ₗ[K] d.sectionSupport (hex.jointRow m q) :=
  let u := (e.sectionsAt m).domRestrict ((d.heightFiltration X).stepImage P m)
  (LinearEquiv.ofInjective u ((e.sectionsAt_injective m).comp (Submodule.subtype_injective _))).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_domRestrict]
      exact e.sectionsAt_joint hex P m q he))

theorem degreeEquiv_val (hex : d.Expansion) (P : Submodule K B) (m q : ℤ)
    (he : ∀ z, e.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X P z)
    (x : (d.heightFiltration X).stepImage P m) :
    (e.degreeEquiv hex P m q he x).val = e.sectionsAt m x.val := rfl

end HeightIso
end

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] (h : G.Reductive)

abbrev tateChain := d.heightFiltration (G.tateUntwist h.smooth)
abbrev extChain := d.heightFiltration (G.extUntwist h.smooth)
abbrev orderLabels := (d.index_geometry h).2
abbrev orderInHeight (m : ℤ) (q : ℕ) := (d.tateChain h).stepImage (G.uOrder q) m
abbrev degreeInHeight (m : ℤ) (q : ℕ) := (d.extChain h).stepImage (G.uDegree q) m
abbrev orderHeightGrade (m : ℤ) (q : ℕ) := Compatible.joint G.uOrder (d.tateChain h) m q

theorem order_compatible : Compatible (d.tateChain h) (d.extChain h) h.splitSymbols where
  maps := h.initialUntwist_height d
  onto m q _ := d.bifiltration_lift h m q

def jointComparison (m : ℤ) (q : ℕ) :
    d.orderHeightGrade h m q ≃ₗ[K] d.degreeInHeight h m q :=
  (d.order_compatible h).equiv m q

/-- Formula for the actual comparison of the two quotients. -/
theorem jointComparison_formula (m : ℤ) (q : ℕ)
    (x : (d.tateChain h).meetAt (G.uOrder q) m) :
    (d.jointComparison h m q
      (Submodule.Quotient.mk ((d.tateChain h).meetClass (G.uOrder q) m x))).val =
      (d.extChain h).stepClass m ⟨h.initialUntwist q ⟨x.val,x.property.1⟩,
        h.initialUntwist_height d m q _ x.property.2⟩ :=
  congrArg Subtype.val ((d.order_compatible h).equiv_class m q x)

/-- One choice for all heights and degrees, with both gradings read on the
same algebra isomorphism of Theorem B. -/
def extRows := (d.ext_graded h).choose

theorem extRows_degree (q : ℕ) (z : d.GrW (G.extUntwist h.smooth)) :
    (d.extRows h).equiv z ∈ d.cartanPiece d.degree q ↔
      d.inducedPiece (G.extUntwist h.smooth) (G.uDegree q) z := by
  obtain ⟨_,_,_,_,_,_,he⟩ := (d.ext_graded h).choose_spec
  exact he q z

def jointSections (m : ℤ) (q : ℕ) :
    d.orderHeightGrade h m q ≃ₗ[K] d.sectionSupport ((d.orderLabels h).jointRow m q) :=
  (d.jointComparison h m q).trans
    ((d.extRows h).degreeEquiv (d.orderLabels h) (G.uDegree q) m q (d.extRows_degree h q))

theorem jointSections_val (m : ℤ) (q : ℕ) (z : d.orderHeightGrade h m q) :
    (d.jointSections h m q z).val =
      (d.extRows h).sectionsAt m (d.jointComparison h m q z).val := rfl

def jointInduced (m : ℤ) (q : ℕ) :
    d.orderHeightGrade h m q ≃ₗ[K]
      (∀ i : (d.orderLabels h).jointRow m q, d.nabla i.val.val) :=
  (d.jointSections h m q).trans (d.sectionReadEquiv _)

theorem jointSize (m : ℤ) (q : ℕ) :
    Module.finrank K (d.orderHeightGrade h m q) =
      ∑ i ∈ (d.orderLabels h).jointRow m q, Module.finrank K (d.nabla i.val) :=
  (d.jointSections h m q).finrank_eq.trans
    (d.sectionSupport_size (d.ext_character h).finite_sections _)

end CharTwo.AffineGroup.Flag.Data
