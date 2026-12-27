import CharTwo.BarFiniteYonedaGeometry
import CharTwo.BarFiniteYonedaArrowsNatural

/-!
# First-kernel self-Ext from finite long exact sequences

In degree n+1 there are n+1 displayed middle terms. Every diagram
commutes on the actual arrows, with no kernel objects specified. The
quotient is identified with the entire degree of the derived algebra
used in Theorem A. The formula maps for evaluation and symbols thus
apply directly to long sequences.
-/

namespace CharTwo.AffineGroup
open Bar.Yoneda.Rational Bar.Yoneda.Rational.Extension
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (G : AffineGroup K A) {p q : ℕ}
attribute [local instance] finite_first finite_dist


open Symbol Frontier.Tate

abbrev FiniteLongSequence := LongSelf G.firstGroup

abbrev FiniteLongDegree := Long.Classes (Rep.unit G.firstGroup) (Rep.unit G.firstGroup)

def finiteLongDegree (q : ℕ) : G.FiniteLongDegree q ≃ ↥(G.FirstExtq (q+1)) :=
  (unsegmented G.firstGroup q).symm.trans (G.finiteYonedaDegreeDerived (q+1))

def finiteLongClass (e : G.FiniteLongSequence q) : G.SmallYoneda :=
  G.expandYoneda.symm (Long.incl e.project)

theorem expand_finiteLongClass (e : G.FiniteLongSequence q) :
    G.expandYoneda (G.finiteLongClass e) = Long.incl e.project := G.expandYoneda.apply_symm_apply _

theorem finiteLongClass_derived (e : G.FiniteLongSequence q) :
    G.smallYonedaDerived (G.finiteLongClass e) = (G.finiteLongDegree q e.project).val :=
  congrArg G.finiteYonedaDerived (G.expand_finiteLongClass e)

theorem finiteLongClass_sequence (x : G.FiniteSequence (q+1)) :
    G.finiteLongClass x.flatten = G.sequenceClass x := by
  cases x with
  | positive e => exact congrArg G.expandYoneda.symm (Long.incl_project e)

theorem finiteLongClass_equal (e d : G.FiniteLongSequence q) :
    G.finiteLongClass e = G.finiteLongClass d ↔ ∃ r : G.FiniteLongSequence q, e.Step r ∧ d.Step r := by
  rw [← G.smallYonedaDerived.injective.eq_iff,G.finiteLongClass_derived,G.finiteLongClass_derived,
    Subtype.val_injective.eq_iff,(G.finiteLongDegree q).injective.eq_iff,Long.project_eq]
  exact (Long.same_iff e d).trans (Long.common_iff e d)

theorem finiteLongClass_unrestricted (e d : G.FiniteLongSequence q) :
    G.finiteLongClass e = G.finiteLongClass d ↔ e.toLong.Same d.toLong :=
  (G.finiteLongClass_equal e d).trans (Long.common_iff e d).symm

theorem finiteLongClass_target
    (e : Bar.Yoneda.Long (Bar.Yoneda.unitObj G.aug) (Bar.Yoneda.unitObj G.aug) q) :
    ∃ r : G.FiniteLongSequence q, ∀ d, e.Same d → d.Step r.toLong := Long.rational_target e

theorem finiteLongClass_surjective (z : G.FirstExt) (hz : z ∈ G.FirstExtq (q+1)) :
    ∃ e : G.FiniteLongSequence q, G.smallYonedaDerived (G.finiteLongClass e) = z := by
  obtain ⟨x,hx⟩ := (G.finiteLongDegree q).surjective ⟨z,hz⟩
  obtain ⟨e,rfl⟩ := Quotient.exists_rep x
  exact ⟨e,(G.finiteLongClass_derived e).trans (congrArg Subtype.val hx)⟩

theorem finiteLongClass_grade (x : G.SmallYoneda) :
    x ∈ G.smallYonedaGrade (q+1) ↔ ∃ e : G.FiniteLongSequence q, G.finiteLongClass e = x := by
  rw [← G.smallYonedaDerived_degree]
  constructor
  · intro hx
    obtain ⟨e,he⟩ := G.finiteLongClass_surjective _ hx
    exact ⟨e,G.smallYonedaDerived.injective he⟩
  rintro ⟨e,rfl⟩
  rw [G.finiteLongClass_derived]
  exact (G.finiteLongDegree q e.project).property

theorem finiteLongClass_splice (e : G.FiniteLongSequence p) (d : G.FiniteLongSequence q) :
    G.finiteLongClass (e.splice d) = G.finiteLongClass e * G.finiteLongClass d := by
  apply G.expandYoneda.injective
  rw [map_mul,G.expand_finiteLongClass,G.expand_finiteLongClass,G.expand_finiteLongClass,Long.incl_splice]

theorem finiteLongClass_baer (e d : G.FiniteLongSequence q) :
    G.finiteLongClass (e.baer d) = G.finiteLongClass e + G.finiteLongClass d := by
  apply G.expandYoneda.injective
  rw [map_add,G.expand_finiteLongClass,G.expand_finiteLongClass,G.expand_finiteLongClass,Long.incl_baer]

theorem Hom.pullSmallYoneda_long {G : AffineGroup K A} {H : AffineGroup K B} (f : G.Hom H)
    (e : H.FiniteLongSequence q) :
    f.pullSmallYoneda (H.finiteLongClass e) = G.finiteLongClass (e.pull f.first) := by
  apply G.expandYoneda.injective
  rw [Hom.expand_pullSmallYoneda,G.expand_finiteLongClass,H.expand_finiteLongClass]
  exact Long.incl_pull f.first e

theorem finiteYonedaAction_long (g : G.Point K) (e : G.FiniteLongSequence q) :
    G.finiteYonedaAction.act g (G.finiteLongClass e) =
      G.finiteLongClass (e.pull (conjugate g).first) := by
  rw [G.finiteYonedaAction_field,Hom.pullSmallYoneda_long]

namespace Reductive
variable {G} (h : G.Reductive)

theorem finiteLongClass_symbol (e : G.FiniteLongSequence q) :
    ∃ (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ (q+1)),
      G.finiteLongClass e = h.finiteYonedaSymbol (G.fixedSymbol a ha) ∧
      (h.finiteYonedaEvaluation (G.finiteLongClass e)).val =
        G.polyD.restrict (G.initial h.smooth a.val ha) := by
  obtain ⟨x,rfl⟩ := Extension.flatten_surjective e
  obtain ⟨a,ha,hx⟩ := h.finiteExtension_has_symbol x
  rw [G.finiteLongClass_sequence]
  exact ⟨a,ha,(h.finiteYonedaSymbol_sequence x a ha).mp hx,h.finiteYonedaEvaluation_sequence hx⟩

theorem symbol_finiteLongClass (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ (q+1)) :
    ∃ e : G.FiniteLongSequence q, G.finiteLongClass e = h.finiteYonedaSymbol (G.fixedSymbol a ha) := by
  obtain ⟨x,hx⟩ := h.symbol_has_finiteExtension a ha
  exact ⟨x.flatten,(G.finiteLongClass_sequence x).trans ((h.finiteYonedaSymbol_sequence x a ha).mp hx)⟩

theorem finiteLongClass_transfer {e d : G.FiniteLongSequence q} {a b : fixedRing G.σ.toRingHom}
    {ha : a.val ∈ G.m ^ (q+1)} {hb : b.val ∈ G.m ^ (q+1)}
    (he : G.finiteLongClass e = h.finiteYonedaSymbol (G.fixedSymbol a ha))
    (hd : G.finiteLongClass d = h.finiteYonedaSymbol (G.fixedSymbol b hb)) :
    (∃ r : G.FiniteLongSequence q, e.Step r ∧ d.Step r) ↔
      ∃ c : A, a.val - b.val + (c + G.σ c) ∈ G.m ^ (q+1+1) := by
  obtain ⟨x,rfl⟩ := Extension.flatten_surjective e
  obtain ⟨y,rfl⟩ := Extension.flatten_surjective d
  rw [G.finiteLongClass_sequence] at he hd
  rw [← G.finiteLongClass_equal,G.finiteLongClass_sequence,G.finiteLongClass_sequence,G.sequenceClass_equal]
  exact finiteExtension_transfer (h := h) ((h.finiteYonedaSymbol_sequence x a ha).mpr he)
    ((h.finiteYonedaSymbol_sequence y b hb).mpr hd)

end Reductive

end
end CharTwo.AffineGroup
