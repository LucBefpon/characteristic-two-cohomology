import EveSpinOrbit

/-! Recover the slot action from precisely the cocharacter tests inside
AxisImage.SignedImage. Keep the same split torus, g, w, c, k and marked line. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart

def weights (c : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice n) (k i : Fin n) :
    CharTwo.Lattice m := dualMap c.toLinearMap (chart k i)

theorem weights_pair (c : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice n) (k i : Fin n)
    (v : CharTwo.Lattice m) : pair (weights c k i) v = Direct.exponents k (c v) i := by
  rw [weights,flip_pair,dual_pair,flip_pair,chart_pair,LinearEquiv.coe_coe]

theorem weights_axes (c : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice n) (k : Fin n) :
    Axes (weights c k) := by
  intro i
  obtain ⟨y,hy⟩ := chart_axes k i
  refine ⟨c.symm y,fun j => ?_⟩
  rw [weights_pair,c.apply_symm_apply,← chart_pair,hy]

def ChartTest (π : G.Hom (special K n alt)) (T : G.Torus m)
    (c : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice n) (k : Fin n) : Prop :=
  ∀ (v : CharTwo.Lattice m) (z : Kˣ) i (b : Bool),
    (toMatrix (π.point (T.τ (cocharacter v z)))).mulVec (slot K alt i b) =
      (if b then (z ^ Direct.exponents k (c v) i)⁻¹ else z ^ Direct.exponents k (c v) i).val •
        slot K alt i b

theorem ChartTest.slots {c : CharTwo.Lattice m ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n}
    (ht : ChartTest π T c k) : Slots π T false (weights c k) := by
  intro t i b
  let a := if b = false then weights c k i else -weights c k i
  let v := slot K alt i b
  let P (s : TorusPoints K m) :=
    (toMatrix (π.point (T.τ s))).mulVec v = (character a s).val • v
  have h₁ (y : CharTwo.Lattice m) (z : Kˣ) : P (cocharacter y z) := by
    unfold P v a
    rw [ht]
    cases b
    · simp only [ite_true,Bool.false_eq_true,ite_false,character_pair,weights_pair]
    simp only [Bool.true_eq_false,ite_false,ite_true,character_pair,neg_pair,weights_pair,zpow_neg]
  have h₂ (s : Finset (Fin m)) : P (∏ j ∈ s, cocharacter (unitVector j) (t j)) := by
    induction s using Finset.induction_on with
    | empty => simp [P]
    | insert j s hj ih =>
      unfold P at ih ⊢
      rw [Finset.prod_insert hj,map_mul,map_mul,map_mul,← Matrix.mulVec_mulVec,
        ih,Matrix.mulVec_smul,h₁ _ _,character_mul,Units.val_mul,smul_smul,mul_comm]
  have h := h₂ Finset.univ
  rw [prod_units] at h
  exact h

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  {u : Fin n → J.P} {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

theorem Slots.reflag (h : Slots π J.T o u) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) (h₂ : Axes u)
    (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap) (hi : g⁻¹ = g) :
    ∃ (B C : Subgroup (G.Point K)) (hB : G.Borel B) (hC : G.Borel C) (hBC : B ⊓ C = J.T.τ.range),
      let D := onTorus J.T J.maximal hB hC hBC
      ∃ d : D.Data, Based alt d u ∧ D.Implements g w.toLinearMap ∧
        WeylInvolution d w ∧ w.toLinearMap ∈ d.reflections ∧ WedgeCell π red D g w r o := by
  obtain ⟨hn,hd⟩ := ambient_bounds hl hr he
  obtain ⟨B,C,hB,hC,hBC,hb⟩ := h.chamber red hπ hn hd J.maximal h₂
  let D := onTorus J.T J.maximal hB hC hBC
  obtain ⟨d⟩ := D.data_exists red
  refine ⟨B,C,hB,hC,hBC,d,hb d,hw,weyl_of_normalizer red d hw hi,
    normalizer_reflections red d hw,?_⟩
  exact Slots.wedge_cell (J := D) h red hπ hl hr he h₂ (hb d) hg hw hi

theorem ChartTest.cell_iff {c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n} {k : Fin n}
    (ht : ChartTest π J.T c k) (red : G.Reductive) (hπ : CentralIsogeny π)
    (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r)
    (hg : Swaps r (toMatrix (π.point g))) (hw : J.Implements g w.toLinearMap)
    (hi : g⁻¹ = g) (d : J.Data) (x : Null G) (hx : project π x.val = printed K n r alt) :
    OpenCell J (expPoint red x).val g ↔ ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots :=
  ht.slots.cell_iff red hπ hl hr he (weights_axes c k) hg hw hi d x false hx

#print axioms weights_axes
#print axioms ChartTest.slots
#print axioms Slots.reflag
#print axioms ChartTest.cell_iff
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
