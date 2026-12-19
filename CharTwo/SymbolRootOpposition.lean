import CharTwo.SymbolRootRows
import CharTwo.SymbolReflectionPairing
import CharTwo.SymbolCentralHeight
import CharTwo.SymbolNormal
import CharTwo.SymbolOrdinary

/-!
# The actual partition of ordinary dominant weights by opposition

We choose one member of each two-element orbit by a fixed encoding
of integral lattice points. The choice concerns only the order of the
summands. The fixed rows are the genuine self-dual dominant rows.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def offRow (m : ℕ) : Finset F.P :=
  ((d.finite_proper m).subset
    (t := {i | d.Dominant i ∧ d.properHeight i = m ∧
      Encodable.encode i < Encodable.encode (-d.w₀ i)})
      (fun _ h => ⟨h.1,h.2.1.le⟩)).toFinset

theorem mem_offRow {m : ℕ} {i : F.P} : i ∈ d.offRow m ↔
    d.Dominant i ∧ d.properHeight i = m ∧ Encodable.encode i < Encodable.encode (-d.w₀ i) :=
  Set.Finite.mem_toFinset _

theorem offRow_ne {m : ℕ} (i : d.offRow m) : i.val ≠ -d.w₀ i.val :=
  fun he => ((d.mem_offRow.mp i.property).2.2.ne (congrArg Encodable.encode he))

theorem offRow_not_swapped {m : ℕ} (i j : d.offRow m) :
    (i.val,-d.w₀ i.val) ≠ (-d.w₀ j.val,j.val) := by
  intro h
  have hx := (d.mem_offRow.mp i.property).2.2
  rw [show i.val = -d.w₀ j.val from congrArg Prod.fst h,
    show -d.w₀ (-d.w₀ j.val) = j.val from by
      rw [← show i.val = -d.w₀ j.val from congrArg Prod.fst h]
      exact congrArg Prod.snd h] at hx
  exact (d.mem_offRow.mp j.property).2.2.not_ge hx.le

namespace Expansion
variable {d} (e : d.Expansion)

theorem opposition_distinct (m : ℕ) : Function.Injective
    (BigCell.allPairs e.doubled m (fun i : d.offRow m => (i.val,-d.w₀ i.val))) := by
  have h₁ (i : e.row m) (j : d.offRow m) : (i.val.val,i.val.val) ≠ (j.val,-d.w₀ j.val) :=
    fun h => d.offRow_ne j ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
  have h₂ (i : e.row m) (j : d.offRow m) : (i.val.val,i.val.val) ≠ (-d.w₀ j.val,j.val) :=
    fun h => d.offRow_ne j ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h))
  rintro (i|i|i) (j|j|j) h
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (congrArg Prod.fst h)))
  · exact (h₁ i j h).elim
  · exact (h₂ i j h).elim
  · exact (h₁ j i h.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h)))
  · exact (d.offRow_not_swapped i j h).elim
  · exact (h₂ j i h.symm).elim
  · exact (d.offRow_not_swapped j i h.symm).elim
  · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (congrArg Prod.snd h)))

def opposition (hr : d.Reverses) : BigCell.Opposition e.doubled where
  Other m := ↥(d.offRow m)
  finite _ := inferInstance
  pair _ i := (i.val,-d.w₀ i.val)
  heights m i := by
    change d.properHeight i.val + d.properHeight (-d.w₀ i.val) = _
    rw [e.proper_star hr,(d.mem_offRow.mp i.property).2.1,two_mul]
  distinct := e.opposition_distinct

theorem listed (w : d.Representative) (h : d.Opposes)
    (B : BigCell d.boundedWeights) {i : F.P} (hi : d.Dominant i)
    {m : ℕ} (hm : d.properHeight i = m) :
    ∃ j, (i,-d.w₀ i) = ((e.opposition (h.reverses w)).list B).wt m j := by
  rcases lt_trichotomy (Encodable.encode i) (Encodable.encode (-d.w₀ i)) with hl|he|hl
  · exact ⟨.inr (.inl ⟨i,d.mem_offRow.mpr ⟨hi,hm,hl⟩⟩),rfl⟩
  · have hs : i = -d.w₀ i := Encodable.encode_injective he
    let j : d.Λ := ⟨i,(d.mem_Λ i).mpr ⟨hs,hi⟩⟩
    have hj : j ∈ e.row m := e.mem_row.mpr ((e.proper_self j.property.1).symm.trans hm)
    exact ⟨.inl ⟨j,hj⟩,Prod.ext rfl hs.symm⟩
  · have hs : -d.w₀ (-d.w₀ i) = i := by rw [map_neg,w.involution,neg_neg]
    have hh : -d.w₀ i ∈ d.offRow m := d.mem_offRow.mpr
      ⟨h.dominant w hi,(e.proper_star (h.reverses w) i).trans hm,by rw [hs]; exact hl⟩
    exact ⟨.inr (.inr ⟨_,hh⟩),Prod.ext hs.symm rfl⟩

end Expansion

namespace RootGroups
variable {d} (R : d.RootGroups) (hp : d.PositiveHeights) (w : d.Representative)
  (hd : w.Dense) (h : d.Opposes) (e : d.Expansion)

/-- The two-sided calculation uses the ordinary height with the
central term, in order to have finite ordinary stages. -/
abbrev cell : BigCell d.boundedWeights := R.bounded (w.bigCell (R.contracts hp) hd)

theorem covers : (R.cell hp w hd).Covers ((e.opposition (h.reverses w)).list (R.cell hp w hd)) := by
  rintro ⟨i,j⟩ ⟨a,ha,hx⟩ hm
  have hi : d.Dominant i := R.dominant_regular hx ha
  have hj : j = -d.w₀ i := (w.matched (R.contracts hp) hd (i,j)).mp hm
  subst j
  exact ⟨(d.properHeight i).toNat,
    e.listed w h (R.cell hp w hd) hi (Int.toNat_of_nonneg hi.nonneg_proper).symm⟩

theorem self_matched (m : ℕ) (i : e.doubled.Index m) :
    (R.cell hp w hd).Matched (e.doubled.half m i,e.doubled.half m i) :=
  (w.matched (R.contracts hp) hd _).mpr ((d.mem_Γ _).mp i.val.property.1)

/-- The ordinary numerical bound yet to be supplied by an integral
coordinate model and the ordinary character formula. -/
def dimensionBound : Prop :=
  (R.cell hp w hd).Lower ((e.opposition (h.reverses w)).list (R.cell hp w hd))

variable [Algebra.FiniteType K A]

def ordinary (hn : ∀ i : d.Λ, G.Induced d.weights i.val ≠ ⊥)
    (hl : R.dimensionBound hp w hd h e) :
    (R.cell hp w hd).Ordinary (e.opposition (h.reverses w)) where
  cover := R.covers hp w hd h e
  lower := hl
  finite := induced_finite (w.bigCell (R.contracts hp) hd) (R.contracts hp) w (h.reverses w)
  matched := R.self_matched hp w hd e
  normalized m i := by
    let s := Classical.choice (normal_section (w.bigCell (R.contracts hp) hd) (R.contracts hp)
      (hn (show e.row m from i).val))
    exact ⟨s.f,s.norm,s.fixed⟩

end RootGroups
end
end CharTwo.AffineGroup.Flag.Data
