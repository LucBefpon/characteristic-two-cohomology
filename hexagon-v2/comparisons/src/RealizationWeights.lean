import PhaseTwo.ManuscriptSteinbergNormal
import PhaseTwo.LoopWeight
import PhaseTwo.ACOuter
import CharTwo.MinorChamber

/-!
# Principal functions for every dominant character on the actual torus

No bijectivity of the map to simple-coroot coordinates is required.
Take a determinant on a block with specified central character. A block
through a simple root, cut by a scaled fundamental weight, gives a positive
multiple on one coordinate. A full block through a central weight gives a
positive multiple of that weight itself. Saturation then handles the
indices of the two lattices.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Extension.FaceData CharTwo.PhaseTwo.AC
open PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B]
  {H : AffineGroup L B} {D : H.Flag} {E : D.Data} {a b : D.P}

theorem realizesAdd (ha : BigCell.Realizes E a) (hb : BigCell.Realizes E b) :
    BigCell.Realizes E (a+b) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨x*y,fun u hu t v hv => ?_⟩
  rw [map_mul,hx _ hu _ _ hv,hy _ hu _ _ hv,character_add,Units.val_mul]

theorem realizesMul (ha : BigCell.Realizes E a) (n : ℕ) : BigCell.Realizes E (n • a) := by
  obtain ⟨x,hx⟩ := ha
  refine ⟨x^n,fun u hu t v hv => ?_⟩
  rw [map_pow,hx _ hu _ _ hv,← natCast_zsmul,character_smul,zpow_natCast,
    Units.val_pow_eq_pow_val]

section Blocks
variable [Infinite L]

theorem centralOrthogonal (g : Geometry E) (ha : a ∈ E.roots)
    (hb : CentralWeight E b) : E.metric a b = 0 := by
  have hp : E.Dominant b := (g.support.positive.dominant_simple _).mpr
    (fun x hx => (hb ⟨x,hx⟩).ge)
  have hn : E.Dominant (-b) := by
    apply (g.support.positive.dominant_simple _).mpr
    intro x hx
    rw [neg_pair,show Lattice.pair b (E.coroot x) = 0 from hb ⟨x,hx⟩,neg_zero]
  have h0 := hp _ ha
  have h1 := hn _ ha
  rw [neg_pair] at h1
  have he := E.metric_pair ha b
  rw [show Lattice.pair b (E.coroot a) = 0 by omega,zero_mul,E.metric_symm b a] at he
  omega

variable (E) (V : PhaseTwo.ManuscriptPicard.Unipotent.CrossSection.Highest D)

/-- Fix the central component by testing all integral weights in the
kernel of the simple-coroot map against the invariant metric. -/
def block (a : D.P) : Finset V.I :=
  Finset.univ.filter fun j => ∀ c, CentralWeight E c → E.metric (V.wt j) c = E.metric a c

variable {E}

theorem blockClosed {z : D.P} (hz : ∀ c, CentralWeight E c → E.metric z c = 0) :
    V.ClosedFor (block E V a) z := by
  intro i j hj n _ he
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun c hc => ?_⟩
  rw [he,E.index_metric_add,E.metric_smul,hz c hc,mul_zero,add_zero]
  exact (Finset.mem_filter.mp hj).2 c hc

theorem blockCut (g : Geometry E) : V.IsCut (block E V a) E :=
  fun _ hz => blockClosed V (fun _ => centralOrthogonal g hz)

theorem blockNegative (g : Geometry E) {z : D.P} (hz : z ∈ E.roots) :
    V.ClosedFor (block E V a) (-z) := by
  apply blockClosed V
  intro c hc
  rw [E.metric_neg,centralOrthogonal g hz hc,neg_zero]

theorem centralMass (g : Geometry E) (P : Pins E) (ha : CentralWeight E a) :
    V.mass (block E V a) = (block E V a).card • a := by
  let S := block E V a
  let m := V.mass S
  let z := m - (S.card : ℤ) • a
  have hz : CentralWeight E z := by
    intro i
    have hp : Lattice.pair m (E.coroot i.val) = 0 :=
      V.pairing_zero S (P _ (node_root i)) (node_root i)
        (blockCut V g _ (node_root i)) (blockNegative V g (node_root i))
    rw [show z = _ from rfl,sub_pair,smul_pair,hp,ha i,mul_zero,sub_zero]
  have he : E.metric m z = (S.card : ℤ) * E.metric a z := by
    change E.metric (∑ j ∈ S, V.wt j) z = _
    rw [metric_sum_left]
    calc
      _ = ∑ _ ∈ S, E.metric a z := Finset.sum_congr rfl fun j hj =>
        (Finset.mem_filter.mp hj).2 z hz
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have h0 : E.metric z z = 0 := by
    unfold z at *
    rw [E.metric_sub,E.metric_smul,he,sub_self]
  have : z = 0 := by
    by_contra hn
    exact (E.metric_pos hn).ne' h0
  rw [← natCast_zsmul]
  exact sub_eq_zero.mp this

/-- The determinant of the selected part of the zero central block
has a strictly positive label at the selected node. -/
theorem positiveLabel (i : Node E) {m w : D.P} {n : ℕ} (hn : 0 < n)
    (hw : ∀ j : Node E, Lattice.pair w (E.coroot j.val) = if i = j then (n : ℤ) else 0)
    (hm : ∀ j : Node E, j ≠ i → Lattice.pair m (E.coroot j.val) = 0)
    (hp : 0 < E.metric m w) (hz : ∀ c, CentralWeight E c → E.metric m c = 0) :
    0 < Lattice.pair m (E.coroot i.val) := by
  let k := Lattice.pair m (E.coroot i.val)
  have h : CentralWeight E ((n : ℤ) • m - k • w) := by
    intro j
    rw [sub_pair,smul_pair,smul_pair,hw j]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl,mul_comm,sub_self]
    rw [ite_eq_right (Ne.symm hji),hm j hji,mul_zero,mul_zero,sub_zero]
  have he := hz _ h
  rw [E.metric_symm,E.metric_sub,E.metric_smul,E.metric_smul,E.metric_symm w m,
    sub_eq_zero] at he
  have hne : m ≠ 0 := fun eq => hp.ne' (by rw [eq,E.metric_zero])
  have hpos : 0 < k * E.metric m w := he ▸ mul_pos (show (0 : ℤ) < n by omega) (E.metric_pos hne)
  exact (mul_pos_iff_of_pos_right hp).mp hpos

end Blocks

variable [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

theorem nodeFunction (g : Geometry E) (i : Node E) :
    ∃ m : D.P, BigCell.Realizes E m ∧ 0 < Lattice.pair m (E.coroot i.val) ∧
      ∀ j : Node E, j ≠ i → Lattice.pair m (E.coroot j.val) = 0 := by
  obtain ⟨n,w,hn,hw⟩ := PhaseTwo.Loop.fundamental g.support i
  obtain ⟨V,k,hk⟩ := BigCell.carries g.separating E i.val
  obtain ⟨P⟩ := g.pins
  have hd : E.Dominant w := by
    apply (g.support.positive.dominant_simple w).mpr
    intro a ha
    let j : Node E := ⟨a,ha⟩
    change 0 ≤ Lattice.pair w (E.coroot j.val)
    rw [hw j]
    split <;> simp
  let S := block E V 0 ∩ V.chamber E w
  have hs {z : D.P} (hb : V.ClosedFor (block E V 0) z) (hc : 0 ≤ E.metric z w) :
      V.ClosedFor S z := by
    intro x y hy l hl he
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_inter.mpr ⟨hb _ _ hy₁ l hl he,V.chamber_closed hc _ _ hy₂ l hl he⟩
  have cut : V.IsCut S E := fun a ha =>
    hs (blockCut V g _ ha) ((metric_nonneg_iff ha w).mpr (hd _ ha))
  have hm (j : Node E) (hji : j ≠ i) : Lattice.pair (V.mass S) (E.coroot j.val) = 0 := by
    have h0 := E.metric_pair (node_root j) w
    rw [hw j,ite_eq_right (Ne.symm hji),zero_mul,E.metric_symm w j.val] at h0
    exact V.pairing_zero S (P _ (node_root j)) (node_root j) (cut _ (node_root j))
      (hs (blockNegative V g (node_root j)) (by rw [E.metric_neg];omega))
  refine ⟨_,V.realize S cut,positiveLabel i hn hw hm ?_ ?_,hm⟩
  · have hk' : k ∈ S := by
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      · intro c hc
        rw [hk,centralOrthogonal g (node_root i) hc,E.metric_zero]
      rw [hk,E.metric_pos_iff (node_root i),hw i,ite_eq_left rfl]
      omega
    rw [PhaseTwo.ManuscriptPicard.Unipotent.CrossSection.Highest.mass,metric_sum_left]
    exact Finset.sum_pos (fun j hj => (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2)
      ⟨k,hk'⟩
  intro c hc
  rw [PhaseTwo.ManuscriptPicard.Unipotent.CrossSection.Highest.mass,metric_sum_left]
  apply Finset.sum_eq_zero
  intro j hj
  exact ((Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2 c hc).trans (E.metric_zero c)

variable [IsIntegrallyClosed B]

theorem centralFunction (g : Geometry E) (ha : CentralWeight E a) :
    BigCell.Realizes E a := by
  obtain ⟨V,k,hk⟩ := BigCell.carries g.separating E a
  obtain ⟨P⟩ := g.pins
  have hk' : k ∈ block E V a := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun _ _ => by rw [hk]⟩
  apply BigCell.saturated g a (Finset.card_pos.mpr ⟨k,hk'⟩)
  rw [← centralMass V g P ha]
  exact V.realize _ (blockCut V g)

/-- Kill one simple-coroot coordinate at a time. Integers used in the
subtraction become nonnegative multiplicities before saturation. -/
theorem dominantFunction (g : Geometry E) (ha : E.Dominant a) :
    BigCell.Realizes E a := by
  suffices ∀ S : Finset (Node E), ∀ b : D.P, E.Dominant b →
      (∀ i : Node E, i ∉ S → Lattice.pair b (E.coroot i.val) = 0) →
        BigCell.Realizes E b from
    this Finset.univ a ha (fun i hi => (hi (Finset.mem_univ i)).elim)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro b _ hz
    exact centralFunction g (fun i => hz i (Finset.notMem_empty _))
  | @insert i S hi ih =>
    intro b hb hz
    obtain ⟨m,hr,hp,hm⟩ := nodeFunction g i
    let k := Lattice.pair m (E.coroot i.val)
    let r := Lattice.pair b (E.coroot i.val)
    have hk : 0 < k := hp
    have hR : 0 ≤ r := hb _ (node_root i)
    let c := k • b - r • m
    have he (j : Node E) : Lattice.pair c (E.coroot j.val) =
        if j = i then 0 else k * Lattice.pair b (E.coroot j.val) := by
      rw [show c = _ from rfl,sub_pair,smul_pair,smul_pair]
      by_cases h : j = i
      · subst j
        rw [ite_eq_left rfl,mul_comm,sub_self]
      rw [ite_eq_right h,hm j h,mul_zero,sub_zero]
    have hd : E.Dominant c := by
      apply (g.support.positive.dominant_simple _).mpr
      intro x hx
      let j : Node E := ⟨x,hx⟩
      change 0 ≤ Lattice.pair c (E.coroot j.val)
      rw [he]
      split
      · exact le_rfl
      exact mul_nonneg hk.le (hb _ (node_root j))
    have hc := ih c hd (fun j hj => by
      rw [he]
      split
      · rfl
      next h => rw [hz j (by simp only [Finset.mem_insert,not_or]; exact ⟨h,hj⟩),mul_zero])
    apply BigCell.saturated g b (m := k.toNat) (by omega)
    have hsum : k.toNat • b = c + r.toNat • m := by
      rw [← natCast_zsmul,← natCast_zsmul,Int.toNat_of_nonneg hk.le,Int.toNat_of_nonneg hR]
      exact (sub_add_cancel _ _).symm
    rw [hsum]
    exact realizesAdd hc (realizesMul hr _)

#print axioms dominantFunction

end PhaseTwo.Manuscript.Forms.Realization
