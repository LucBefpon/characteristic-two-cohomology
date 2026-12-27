import CharTwo.LocalGradeAction
import CharTwo.LocalBorelFamily

/-!
# The bottom two grades separate all degree-one parameters

For any ordered product of distinct degree-one root parameters, its
action on a bottom vector is additive modulo nonnegative grades.
Projection to the individual shifted weights recovers every parameter.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {S : Finset F.P} {a : F.P}
    (g : d.Grade S a) (p : d.RootGroups) {f : G.lie}

abbrev nonnegative (d : F.Data) (a : F.P) := d.grades a (fun m => 0 ≤ m)
abbrev aboveBottom (d : F.Data) (a : F.P) := d.grades a (fun m => -1 ≤ m)
abbrev middle (d : F.Data) (a : F.P) := d.grades a (fun m => m = 0)

theorem grades_mono (d : F.Data) {P Q : ℤ → Prop} (hpq : ∀ m, P m → Q m) :
    d.grades a P ≤ d.grades a Q := fun _ hx _ hn => hx _ (mt (hpq _) hn)

def Grade.One (d : F.Data) (S : Finset F.P) (a : F.P) (i : ↥d.roots) :
    Prop := i.val ∈ S ∧ Lattice.pair i.val (d.coroot a) = 1

namespace RootGroups

def arrow (f : G.lie) (i : ↥d.roots) := G.model.ad f (p.root i.val i.property).plus.vector

theorem arrow_weight (hf : F.T.Weight (-a) f) (i : ↥d.roots) :
    F.T.Weight (-a + i.val) (p.arrow f i) := by
  have h := (p.root i.val i.property).plus.term_weight hf 1
  rw [Nat.cast_one,one_smul,Parameter.term_one] at h
  exact h

def shift (l : List ↥d.roots) (z : ↥d.roots → K) (f : G.lie) :=
  ∑ i ∈ l.toFinset, z i • p.arrow f i

theorem shift_proj (hf : F.T.Weight (-a) f) {l : List ↥d.roots} {i : ↥d.roots}
    (hi : i ∈ l) (z : ↥d.roots → K) :
    d.weightProj (-a + i.val) (p.shift l z f) = z i • p.arrow f i := by
  rw [shift,map_sum,Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr hi),
    map_smul,d.weightProj_same (p.arrow_weight hf i)]
  intro j _ hj
  rw [map_smul,d.weightProj_other (fun e => hj (Subtype.ext (add_left_cancel e.symm)))
    (p.arrow_weight hf j), smul_zero]

omit [Algebra.FiniteType K A] [Infinite K] [CharP K 2] in
theorem factors_congr {l : List ↥d.roots} {z t : ↥d.roots → K}
    (h : ∀ i ∈ l, z i = t i) : p.factors l z = p.factors l t :=
  congrArg List.prod (List.map_congr_left (fun i hi => congrArg _ (h i hi)))

end RootGroups

namespace Grade
include g

theorem arrow_ne (hp : ∀ a (ha : a ∈ d.roots), (p.root a ha).plus.vector ≠ 0)
    {i : ↥d.roots} (hi : One d S a i) :
    p.arrow (p.vectors a) i ≠ 0 := by
  rw [RootGroups.arrow,p.vectors_eq g.root,G.model.ad_symm]
  exact g.lower_injective _ hi.1 hi.2 (p.root _ i.property).plus.vector_weight
    (hp _ i.property)

theorem shift_above (hf : F.T.Weight (-a) f) {l : List ↥d.roots}
    (hl : ∀ i ∈ l, One d S a i) (z : ↥d.roots → K) :
    p.shift l z f ∈ d.aboveBottom a := by
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply d.grade_mem (p.arrow_weight hf i)
  rw [add_pair,neg_pair,g.two,(hl i (List.mem_toFinset.mp hi)).2]
  decide

theorem first (hf : F.T.Weight (-a) f) {i : ↥d.roots} (hi : One d S a i) (t : K) :
    localAd ((p.root i.val i.property).plus.u t) f - (f + t • p.arrow f i) ∈
      d.nonnegative a := by
  apply Parameter.through_one
  intro n hn
  apply d.grade_mem ((p.root i.val i.property).plus.term_weight hf n)
  rw [add_pair,neg_pair,smul_pair,g.two,hi.2]
  omega

omit g in
theorem raises {i : ↥d.roots} (hi : One d S a i) {v : G.lie} (hv : v ∈ d.aboveBottom a)
    (t : K) : localAd ((p.root i.val i.property).plus.u t) v - v ∈ d.nonnegative a := by
  refine d.grade_map (localAd ((p.root i.val i.property).plus.u t) - LinearMap.id) (d.nonnegative a) ?_ hv
  intro b x hb hx
  apply Parameter.through_zero
  intro n hn
  apply d.grade_mem ((p.root i.val i.property).plus.term_weight hx n)
  rw [add_pair,smul_pair,hi.2]
  omega

theorem low_expansion (hf : F.T.Weight (-a) f) {l : List ↥d.roots}
    (hl : ∀ i ∈ l, One d S a i) (hd : l.Nodup) (z : ↥d.roots → K) {u : G.lie}
    (hu : u ∈ d.nonnegative a) (c : K) :
    localAd (p.factors l z) (c • f + u) - c • (f + p.shift l z f) ∈ d.nonnegative a := by
  induction l with
  | nil =>
    simpa only [RootGroups.factors,List.map_nil,List.prod_nil,localAd_one,RootGroups.shift,
      List.toFinset_nil,Finset.sum_empty,add_zero,add_sub_cancel_left] using hu
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hd
    have hi' := hl i List.mem_cons_self
    have hl' : ∀ j ∈ l, One d S a j := fun j hj => hl j (List.mem_cons_of_mem i hj)
    let q := (p.root i.val i.property).plus
    have hm : localAd (q.u (z i))
        (localAd (p.factors l z) (c • f + u) - c • (f + p.shift l z f)) ∈ d.nonnegative a :=
      q.into_grades d (by intro m hm n;rw [hi'.2];omega) (ih hl' hd) _
    have hn := (d.nonnegative a).smul_mem c ((d.nonnegative a).add_mem
      (g.first p hf hi' (z i)) (raises p hi' (g.shift_above p hf hl' z) (z i)))
    rw [map_sub,map_smul,map_add (localAd (q.u (z i))) f] at hm
    rw [← add_sub_add_comm] at hn
    rw [show p.factors (i::l) z = q.u (z i) * p.factors l z from rfl,localAd_mul,
      show p.shift (i::l) z f = z i • p.arrow f i + p.shift l z f by
        rw [RootGroups.shift,List.toFinset_cons,Finset.sum_insert (mt List.mem_toFinset.mp hi)]
        rfl,
      ← add_assoc]
    rw [smul_sub] at hn
    have he := (d.nonnegative a).add_mem hm hn
    rw [sub_add_sub_cancel] at he
    exact he

theorem low_compare (hf : F.T.Weight (-a) f) (hfn : f ≠ 0)
    {l : List ↥d.roots} (hl : ∀ i ∈ l, One d S a i) (hd : l.Nodup)
    (ha : ∀ i ∈ l, p.arrow f i ≠ 0) {z t : ↥d.roots → K} {u v : G.lie}
    (hu : u ∈ d.nonnegative a) (hv : v ∈ d.nonnegative a) {c e : K} (hc : c ≠ 0)
    (h : localAd (p.factors l z) (c • f + u) = localAd (p.factors l t) (e • f + v)) :
    c = e ∧ (∀ i ∈ l, z i = t i) := by
  have hh : ∀ b : F.P, Lattice.pair b (d.coroot a) < 0 →
      c • (d.weightProj b f + d.weightProj b (p.shift l z f)) =
      e • (d.weightProj b f + d.weightProj b (p.shift l t f)) := by
    intro b hb
    have h₁ := g.low_expansion p hf hl hd z hu c b (not_le.mpr hb)
    have h₂ := g.low_expansion p hf hl hd t hv e b (not_le.mpr hb)
    rw [h,map_sub,map_smul,map_add _ f,sub_eq_zero] at h₁
    rw [map_sub,map_smul,map_add _ f,sub_eq_zero] at h₂
    exact h₁.symm.trans h₂
  have hb : Lattice.pair (-a) (d.coroot a) = -2 := by rw [neg_pair,g.two]
  have he := hh (-a) (by omega)
  rw [d.weightProj_same hf,g.shift_above p hf hl z (-a) (by omega),
    g.shift_above p hf hl t (-a) (by omega),add_zero] at he
  obtain rfl := smul_left_injective K hfn he
  refine ⟨rfl,fun i hi => ?_⟩
  have hi' := hh (-a + i.val) (by rw [add_pair,hb,(hl i hi).2];decide)
  rw [p.shift_proj hf hi,p.shift_proj hf hi] at hi'
  exact smul_left_injective K (ha i hi) (add_left_cancel (smul_right_injective G.lie hc hi'))

end Grade
end
end CharTwo.AffineGroup.Flag.Data
