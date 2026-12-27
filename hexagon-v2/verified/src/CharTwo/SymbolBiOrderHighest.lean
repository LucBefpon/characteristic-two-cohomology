import CharTwo.SymbolBiOrderDetection
import CharTwo.SymbolBiOrderJoint

/-! # Exact order of every nonzero highest vector, for an arbitrary flag -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open BiOrder

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (h : G.Reductive)

def orderSectionData : d.SectionData :=
  (root_structure K G h F d).1.sectionData (root_structure K G h F d).2 h

/-- A nonzero homogeneous highest vector in self-Ext has precisely the
degree and maximal weight height read from its own inducing label. -/
theorem ext_highest_labels {q : ℕ} {a : F.P} {y : Untwist K G.FirstExt}
    (hy : y ∈ G.uDegree q) (hn : y ≠ 0)
    (ht : d.weights.Highest (G.extUntwist h.smooth).rep.onPoints a y) :
    a ∈ d.Λ ∧ d.degree a = q ∧ y ∈ d.extLevel h (d.height a) ∧
      y ∉ d.extLevel h (d.height a - 1) := by
  let e := d.extRows h
  obtain ⟨ha,hm,hprev⟩ := e.highest_level (d.orderSectionData h) ht hn
  refine ⟨ha,?_,hm,hprev⟩
  let x : d.extLevel h (d.height a) := ⟨y,hm⟩
  obtain ⟨i,hi⟩ := e.readAt_nonzero (d.height a) x hprev
  have he := (e.highest_row (d.orderSectionData h) ht hi).1
  have hdeg := (e.sectionsAt_piece (G.uDegree q) (d.height a) q (d.extRows_degree h q)
    ((d.extChain h).stepClass _ x)).mpr ⟨x,hy,rfl⟩
  by_contra hne
  exact hi ((d.mem_sectionPiece _ _ _).mp hdeg i (fun h' => hne ((congrArg d.degree he).trans h')))

theorem initial_highest {q : ℕ} {a : F.P} (x : G.uOrder q)
    (hx : d.weights.Highest (G.tateUntwist h.smooth).rep.onPoints a x.val) :
    d.weights.Highest (G.extUntwist h.smooth).rep.onPoints a (h.initialUntwist q x) := by
  constructor
  · intro t ht
    rw [h.initialUntwist_points,← map_smul]
    exact congrArg (h.initialUntwist q) (Subtype.ext ((d.weights.mem_eig _).mp hx.1 t ht))
  · intro u hu
    rw [h.initialUntwist_points]
    exact congrArg (h.initialUntwist q) (Subtype.ext (hx.2 u hu))

omit [IsAlgClosed K] in
include h in
theorem first_order {x : Untwist K G.T} (hn : x ≠ 0) :
    ∃ q : ℕ, x ∈ G.uOrder q ∧ x ∉ G.uOrder (q+1) := by
  by_contra! he
  apply hn
  apply h.splitSymbols.separated
  intro q
  induction q with
  | zero => rw [G.uOrder_zero]; exact Submodule.mem_top
  | succ q ih => exact he q ih

/-- No normalization is required. The order witnesses include the nonzero
highest symbol in the corresponding self-Ext degree. -/
theorem highest_exact {a : F.P} {x : Untwist K G.T} (hn : x ≠ 0)
    (hx : d.weights.Highest (G.tateUntwist h.smooth).rep.onPoints a x) :
    a ∈ d.Λ ∧ x ∈ d.tateLevel h (d.height a) ∧ x ∉ d.tateLevel h (d.height a - 1) ∧
    ∃ (q : ℕ) (hq : x ∈ G.uOrder q), d.degree a = q ∧ x ∉ G.uOrder (q+1) ∧
      h.initialUntwist q ⟨x,hq⟩ ≠ 0 ∧
      d.weights.Highest (G.extUntwist h.smooth).rep.onPoints a (h.initialUntwist q ⟨x,hq⟩) := by
  obtain ⟨q,hq,hp⟩ := first_order h hn
  let z : G.uOrder q := ⟨x,hq⟩
  have hh := d.initial_highest h z hx
  have hs : h.initialUntwist q z ≠ 0 := (h.initialUntwist_zero _ _).not.mpr hp
  have he := d.ext_highest_labels h (h.initialUntwist_degree q z) hs hh
  obtain ⟨e,_⟩ := (d.weights_and_degrees h).tate.height
  have ht := e.highest_level (d.orderSectionData h) hx hn
  exact ⟨ht.1,ht.2.1,ht.2.2,q,hq,he.2.1,hp,hs,hh⟩

theorem highest_order {a : F.P} {x : Untwist K G.T} (hn : x ≠ 0)
    (hx : d.weights.Highest (G.tateUntwist h.smooth).rep.onPoints a x) (j : ℤ) :
    x.val ∈ G.orderAt j ↔ j ≤ d.degree a := by
  obtain ⟨_,_,_,q,hq,he,hp,_⟩ := d.highest_exact h hn hx
  rw [← G.mem_uOrderAt,he]
  exact ⟨fun hj => by_contra fun hne => hp (G.uOrder_anti (by omega : q+1 ≤ j.toNat) hj),
    fun hle => G.uOrder_anti (by omega : j.toNat ≤ q) hq⟩

theorem highest_order_nat {a : F.P} {x : Untwist K G.T} (hn : x ≠ 0)
    (hx : d.weights.Highest (G.tateUntwist h.smooth).rep.onPoints a x) (q : ℕ) :
    x ∈ G.uOrder q ↔ q ≤ d.degree a := by
  rw [G.mem_uOrder,← G.orderAt_nat,d.highest_order h hn hx]

end CharTwo.AffineGroup.Flag.Data
