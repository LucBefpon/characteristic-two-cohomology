import CharTwo.SymbolRootOpposition

/-!
# The ordinary rank input as a sum over actual dominant characters

The indexing in the quotient calculations is the disjoint union of
the self-dual rows and two orientations of the non-self-dual rows.
Projection to the first character identifies this disjoint union with
all dominant characters of the auxiliary height. In particular the
remaining ordinary lower estimate can be stated independently of
these choices and independently of a torus ordering.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

def ordinaryRow (m : ℕ) : Finset F.P :=
  ((d.finite_proper m).subset (t := {i | d.Dominant i ∧ d.properHeight i = m})
    (fun _ h => ⟨h.1,h.2.le⟩)).toFinset

theorem mem_ordinaryRow {m : ℕ} {i : F.P} : i ∈ d.ordinaryRow m ↔
    d.Dominant i ∧ d.properHeight i = m := Set.Finite.mem_toFinset _

def ordinarySize (m : ℕ) : ℕ :=
  ∑ i ∈ d.ordinaryRow m, Module.finrank K (G.Induced d.weights i) *
    Module.finrank K (G.Induced d.weights (-d.w₀ i))

variable {d}

namespace Expansion
variable (e : d.Expansion) (w : d.Representative) (h : d.Opposes) (B : BigCell d.boundedWeights)

abbrev labels := (e.opposition (h.reverses w)).list B

theorem labels_spec (m : ℕ) (i : (e.labels w h B).Index m) :
    ((e.labels w h B).wt m i).1 ∈ d.ordinaryRow m ∧
      ((e.labels w h B).wt m i).2 = -d.w₀ ((e.labels w h B).wt m i).1 := by
  rcases i with i|i|i
  · change i.val.val ∈ d.ordinaryRow m ∧ i.val.val = -d.w₀ i.val.val
    exact ⟨d.mem_ordinaryRow.mpr ⟨i.val.property.2,e.row_height _ i⟩,(d.mem_Γ _).mp i.val.property.1⟩
  · obtain ⟨hi,hh,_⟩ := d.mem_offRow.mp i.property
    exact ⟨d.mem_ordinaryRow.mpr ⟨hi,hh⟩,rfl⟩
  · obtain ⟨hi,hh,_⟩ := d.mem_offRow.mp i.property
    change -d.w₀ i.val ∈ d.ordinaryRow m ∧ i.val = -d.w₀ (-d.w₀ i.val)
    exact ⟨d.mem_ordinaryRow.mpr ⟨h.dominant w hi,(e.proper_star (h.reverses w) i.val).trans hh⟩,
      by rw [map_neg,w.involution,neg_neg]⟩

theorem ordinary_rank (m : ℕ) : B.size (e.labels w h B) m = d.ordinarySize m := by
  let L := e.labels w h B
  apply Finset.sum_bij (fun i _ => (L.wt m i).1)
  · exact fun i _ => (e.labels_spec w h B m i).1
  · intro i _ j _ hij
    apply L.distinct m
    exact Prod.ext hij ((e.labels_spec w h B m i).2.trans
      ((congrArg (fun a => -d.w₀ a) hij).trans (e.labels_spec w h B m j).2.symm))
  · intro i hi
    obtain ⟨h₁,h₂⟩ := d.mem_ordinaryRow.mp hi
    obtain ⟨j,hj⟩ := e.listed w h B h₁ h₂
    exact ⟨j,Finset.mem_univ _,(congrArg Prod.fst hj).symm⟩
  · intro i _
    change Module.finrank K (G.Induced d.weights (L.wt m i).1) *
      Module.finrank K (G.Induced d.weights (L.wt m i).2) =
      Module.finrank K (G.Induced d.weights (L.wt m i).1) *
      Module.finrank K (G.Induced d.weights (-d.w₀ (L.wt m i).1))
    rw [show (L.wt m i).2 = -d.w₀ (L.wt m i).1 from (e.labels_spec w h B m i).2]

end Expansion

theorem boundedUnit (d : F.Data) : d.boundedWeights.UnitLaws :=
  ⟨d.unitLaws.torus,d.unitLaws.upper,d.unitLaws.lower,d.unitLaws.χ⟩

abbrev ordinaryStage (d : F.Data) (m : ℕ) : Submodule K A :=
  (biStage (bounded_split d.regular_split) d.boundedUnit m).space

def OrdinaryLower (d : F.Data) : Prop :=
  ∀ m, ∑ n ∈ Finset.range m, d.ordinarySize n ≤ Module.finrank K (d.ordinaryStage m)

theorem RootGroups.ordinaryUpper [Algebra.FiniteType K A] (R : d.RootGroups) (hp : d.PositiveHeights)
    (w : d.Representative) (hd : w.Dense) (h : d.Opposes) (e : d.Expansion) (m : ℕ) :
    Module.Finite K (d.ordinaryStage m) ∧
    Module.finrank K (d.ordinaryStage m) ≤ ∑ n ∈ Finset.range m, d.ordinarySize n := by
  let B := R.cell hp w hd
  let : ∀ i, Module.Finite K (G.Induced d.boundedWeights i) :=
    induced_finite (w.bigCell (R.contracts hp) hd) (R.contracts hp) w (h.reverses w)
  have hu : Module.Finite K (B.stages m).space ∧ Module.finrank K (B.stages m).space ≤
      ∑ n ∈ Finset.range m, B.size (e.labels w h B) n := B.stage_upper (R.covers hp w hd h e) m
  simp only [e.ordinary_rank w h B] at hu
  exact hu

theorem RootGroups.dimensionBound_iff (R : d.RootGroups) (hp : d.PositiveHeights)
    (w : d.Representative) (hd : w.Dense) (h : d.Opposes) (e : d.Expansion) :
    R.dimensionBound hp w hd h e ↔ d.OrdinaryLower := by
  let B := R.cell hp w hd
  change (∀ m, ∑ n ∈ Finset.range m, B.size (e.labels w h B) n ≤
    Module.finrank K (B.stages m).space) ↔ _
  simp only [e.ordinary_rank w h B]
  rfl

end
end CharTwo.AffineGroup.Flag.Data
