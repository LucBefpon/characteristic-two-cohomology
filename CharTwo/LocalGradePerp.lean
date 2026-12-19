import CharTwo.LocalGradeLow
import CharTwo.SymbolCascadeCommute

/-!
# The perpendicular factors do not change the rank-one data

All mixed weights between the highest root and a perpendicular root
vanish. The residual input therefore stays in degree zero and fixed
by the highest-root subgroup, after any ordered perpendicular product.
-/

namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {S C : Finset F.P} {a b : F.P}
    (g : d.Grade S a) (p : d.RootGroups) {f v : G.lie}

namespace RootGroups

def partialSum (C : Finset F.P) (s : F.P → Kˣ) := ∑ b ∈ C, (s b : K) • p.vectors b

omit [Algebra.FiniteType K A] in
theorem vectors_weight (hb : b ∈ d.roots) : F.T.Weight (-b) (p.vectors b) := by
  rw [p.vectors_eq hb]
  exact (p.root _ hb).minus.vector_weight

omit [Algebra.FiniteType K A] in
theorem vectors_ne (h : d.RootSupport) (r : d.NoDouble) (hb : b ∈ d.roots) : p.vectors b ≠ 0 := by
  rw [p.vectors_eq hb]
  exact (p.root _ hb).minus_vector h r hb

end RootGroups

namespace Grade

def Stationary (r : d.Root a) (v : G.lie) : Prop :=
  v ∈ d.middle a ∧ ∀ t : K, localAd (r.plus.u t) v = v

variable (r : d.Root a)
include g

theorem perp_bottom (hb : b ∈ d.perp S a) (q : F.Parameter b)
    (hf : F.T.Weight (-a) f) (t : K) : localAd (q.u t) f = f := by
  apply q.fixed_of_terms
  intro n hn
  exact g.mixed hb (by decide : (-1:ℤ) ≠ 0) (by omega : (n:ℤ) ≠ 0)
    (by rw [neg_one_smul];exact q.term_weight hf n)

theorem perp_middle (hb : b ∈ d.perp S a) (hv : F.T.Weight (-b) v) : Stationary r v := by
  refine ⟨d.grade_mem hv (by rw [neg_pair,(Finset.mem_filter.mp hb).2,neg_zero]),?_⟩
  intro t
  apply r.plus.fixed_of_terms
  intro n hn
  exact g.mixed hb (by omega : (n:ℤ) ≠ 0) (by decide : (-1:ℤ) ≠ 0)
    (by rw [neg_one_smul,add_comm];exact r.plus.term_weight hv n)

theorem perp_preserves (hb : b ∈ d.perp S a) (q : F.Parameter b)
    (hv : Stationary r v) (y : K) : Stationary r (localAd (q.u y) v) := by
  refine ⟨q.into_grades d ?_ hv.1 y,?_⟩
  · intro m hm n
    rw [(Finset.mem_filter.mp hb).2,mul_zero,add_zero,hm]
  intro t
  have h := r.plus.commutes q (by
    intro m n hm hn v hw
    exact g.mixed hb (by omega : (m:ℤ) ≠ 0) (by omega : (n:ℤ) ≠ 0) hw) t y
  rw [← localAd_mul,h.eq,localAd_mul,hv.2]

theorem perp_sum (hC : C ⊆ d.perp S a) (s : F.P → Kˣ) :
    Stationary r (p.partialSum C s) := by
  have h : ∀ b ∈ C, Stationary r (p.vectors b) := fun b hb =>
    g.perp_middle r (hC hb) (p.vectors_weight (g.sys.sub (Finset.mem_filter.mp (hC hb)).1))
  refine ⟨Submodule.sum_mem _ (fun b hb => Submodule.smul_mem _ _ (h b hb).1),?_⟩
  intro t
  rw [RootGroups.partialSum,map_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [map_smul,(h b hb).2]

theorem perp_factors {l : List ↥d.roots} (hl : ∀ i ∈ l, i.val ∈ d.perp S a)
    (z : ↥d.roots → K) (hv : Stationary r v) : Stationary r (localAd (p.factors l z) v) := by
  induction l with
  | nil =>
    rw [RootGroups.factors,List.map_nil,List.prod_nil,localAd_one]
    exact hv
  | cons i l ih =>
    rw [show p.factors (i::l) z = (p.root _ i.property).plus.u (z i) * p.factors l z from rfl,
      localAd_mul]
    exact g.perp_preserves r (hl i List.mem_cons_self) _ (ih fun _ hj =>
      hl _ (List.mem_cons_of_mem i hj)) _

theorem perp_factors_bottom {l : List ↥d.roots} (hl : ∀ i ∈ l, i.val ∈ d.perp S a)
    (z : ↥d.roots → K) (hf : F.T.Weight (-a) f) : localAd (p.factors l z) f = f := by
  induction l with
  | nil => rw [RootGroups.factors,List.map_nil,List.prod_nil,localAd_one]
  | cons i l ih =>
    rw [show p.factors (i::l) z = (p.root _ i.property).plus.u (z i) * p.factors l z from rfl,
      localAd_mul,ih (fun _ hj => hl _ (List.mem_cons_of_mem i hj))]
    exact g.perp_bottom (hl i List.mem_cons_self) _ hf _

end Grade
end
end CharTwo.AffineGroup.Flag.Data
