import CharTwo.SymbolBiOrderSupport
import CharTwo.SymbolBiOrderHeightAction

/-! # A good filtration of every order ideal after untwisting -/

noncomputable section
namespace CharTwo.AffineGroup
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (h : G.Reductive)

namespace Reductive

def orderRep (q : ℕ) : G.Representation (G.uOrder q) :=
  (Representation.stable_rep (G.separating_of_smooth h.smooth) (h.uOrder_stable q)).choose

theorem orderRep_val (q : ℕ) (g : G.Point K) (x : G.uOrder q) :
    ((h.orderRep q).onPoints g x).val = (G.tateUntwist h.smooth).rep.onPoints g x.val :=
  (Representation.stable_rep (G.separating_of_smooth h.smooth)
    (h.uOrder_stable q)).choose_spec.2.2 g x

theorem orderRep_test (q : ℕ) :
    Representation.TestMap (h.orderRep q) (G.tateUntwist h.smooth).rep (G.uOrder q).subtype :=
  (Representation.stable_rep (G.separating_of_smooth h.smooth)
    (h.uOrder_stable q)).choose_spec.2.1

theorem orderRep_symbol (q : ℕ) :
    Representation.TestMap (h.orderRep q) (G.extUntwist h.smooth).rep (h.initialUntwist q) := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points (G.separating_of_smooth h.smooth) _ _ _).mpr
  intro g x
  exact (h.initialUntwist_points q g x).trans
    (congrArg _ (Subtype.ext (h.orderRep_val q g x).symm))

end Reductive

namespace Flag.Data
variable (d : F.Data)

def tateRows : d.HeightIso (G.tateUntwist h.smooth) :=
  (d.weights_and_degrees h).tate.height.choose

def tateHeightRep (m : ℤ) : G.Representation ((d.tateChain h).stepQuotient m) :=
  ((d.tateRows h).height_rep (G.separating_of_smooth h.smooth) m).choose

theorem tateHeight_action (m : ℤ) :
    d.OnHeight (G.tateUntwist h.smooth) m (d.tateHeightRep h m) :=
  ((d.tateRows h).height_rep (G.separating_of_smooth h.smooth) m).choose_spec

theorem orderRep_level (q : ℕ) (m : ℤ) :
    d.W (h.orderRep q) m = (d.tateLevel h m).comap (G.uOrder q).subtype :=
  Submodule.ext fun x => Representation.subtype_level d (h.orderRep_val q) m x

theorem orderLabels_int (m j : ℤ) :
    (d.orderLabels h).aboveRow m (j.toNat : ℤ) = (d.orderLabels h).aboveRow m j := by
  ext i
  rw [Expansion.mem_aboveRow, Expansion.mem_aboveRow]
  have := (d.ext_character h).nonnegative i
  omega

/-- The order-at-least-j piece in the m-th quotient, including j ≤ 0. -/
abbrev orderPiece (m j : ℤ) := d.orderInHeight h m j.toNat

theorem orderPiece_anti (m : ℤ) : Antitone (d.orderPiece h m) :=
  fun _ _ hj => d.orderInHeight_anti h m (Int.toNat_le_toNat hj)

theorem orderPiece_support (m j : ℤ) (e : d.HeightIso (G.tateUntwist h.smooth)) :
    (d.orderPiece h m j).map (e.sectionsAt m) =
      d.sectionSupport ((d.orderLabels h).aboveRow m j) := by
  rw [← d.orderLabels_int h m j]
  exact e.order_support h m j.toNat

/-- A whole row of costandard modules in the height quotient. -/
def orderPieceBlock (m j : ℤ) :
    d.SectionBlock (d.tateHeightRep h m) ⊥ (d.orderPiece h m j)
      ((d.orderLabels h).aboveRow m j) :=
  (d.tateRows h).imageBlock m _ (d.tateHeight_action h m) (h.uOrder_stable j.toNat)
    (d.orderPiece_support h m j _)

theorem orderPiece_chain (m j : ℤ) :
    Chain (d.SectionStep (d.tateHeightRep h m)
      (fun i => d.height i.val = m ∧ j ≤ d.degree i.val)) ⊥ (d.orderPiece h m j) :=
  (d.orderPieceBlock h m j).chain (fun _ hi => (d.orderLabels h).mem_aboveRow.mp hi)

/-- A linear identification with each individual label present once. -/
def orderPieceInduced (m j : ℤ) : d.orderPiece h m j ≃ₗ[K]
    (∀ i : (d.orderLabels h).aboveRow m j, d.nabla i.val.val) :=
  ((Submodule.equivMapOfInjective _ ((d.tateRows h).sectionsAt_injective m)
      (d.orderPiece h m j)).trans
    (LinearEquiv.ofEq _ _ (d.orderPiece_support h m j _))).trans
      (d.sectionReadEquiv _)

/-- The row upstairs, before dividing by the previous height. -/
def orderBlock (m j : ℤ) :
    d.SectionBlock (h.orderRep j.toNat)
      (d.W (h.orderRep j.toNat) (m-1)) (d.W (h.orderRep j.toNat) m)
      ((d.orderLabels h).aboveRow m j) := by
  rw [d.orderRep_level h,d.orderRep_level h]
  exact (d.tateRows h).filteredBlock m _ (h.orderRep_val j.toNat)
    (d.orderPiece_support h m j _)

theorem order_chain (m j : ℤ) :
    Chain (d.SectionStep (h.orderRep j.toNat)
      (fun i => d.height i.val = m ∧ j ≤ d.degree i.val))
        (d.W (h.orderRep j.toNat) (m-1)) (d.W (h.orderRep j.toNat) m) :=
  (d.orderBlock h m j).chain (fun _ hi => (d.orderLabels h).mem_aboveRow.mp hi)

/-- A countable good filtration on the actual order ideal. It includes
all its intrinsic height stages. Every quotient and short exact sequence
has the indicated rational meaning over arbitrary test algebras. -/
theorem order_good (j : ℤ) :
    ∃ J : d.SectionSeries (h.orderRep j.toNat) (fun i => j ≤ d.degree i.val),
      J.Rational (G.separating_of_smooth h.smooth) ∧
      ∀ m : ℤ, ∃ k, J.stage k = d.W (h.orderRep j.toNat) m := by
  let q := j.toNat
  let V := h.orderRep q
  let U (n : ℕ) := d.W V ((n:ℤ)-1)
  have neg (m : ℤ) (hm : m < 0) : d.W V m = ⊥ := by
    unfold V
    rw [d.orderRep_level h]
    ext x
    change x.val ∈ d.W (G.tateUntwist h.smooth).rep m ↔ _
    rw [(d.tateRows h).W_negative hm,Submodule.mem_bot,Submodule.mem_bot]
    exact ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩
  have hz : U 0 = ⊥ := neg _ (by omega)
  have hex (x : G.uOrder q) : ∃ n, x ∈ U n := by
    obtain ⟨m,hm⟩ := d.W_exhaustive V x
    exact ⟨m.toNat+1,d.W_mono V (by omega : m ≤ (↑(m.toNat+1 : ℕ) : ℤ)-1) hm⟩
  have hb (n : ℕ) : ∃ S, (∀ i ∈ S, j ≤ d.degree i.val) ∧
      Nonempty (d.SectionBlock V (U n) (U (n+1)) S) := by
    unfold U
    rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega]
    exact ⟨(d.orderLabels h).aboveRow n j,fun _ hi => ((d.orderLabels h).mem_aboveRow.mp hi).2,
      ⟨d.orderBlock h n j⟩⟩
  obtain ⟨J,hr⟩ := SectionSeries.of_blocks (d := d) (V := V) (P := fun i => j ≤ d.degree i.val) U hz hex hb
  refine ⟨J,J.rational _ (d.ext_character h).finite_sections,fun m => ?_⟩
  by_cases hm : m < 0
  · exact ⟨0,J.zero.trans (neg m hm).symm⟩
  · obtain ⟨k,hk⟩ := hr (m.toNat+1)
    unfold U at hk
    rw [show (↑(m.toNat+1 : ℕ) : ℤ)-1 = m by omega] at hk
    exact ⟨k,hk⟩

end Flag.Data
end CharTwo.AffineGroup
