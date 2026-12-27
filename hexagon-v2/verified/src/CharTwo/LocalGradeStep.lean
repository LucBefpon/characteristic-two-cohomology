import CharTwo.LocalGradePerp

/-!
# One step of recovery in the cascade orbit family

First recover the coefficient of the highest-root summand and all
grade-one parameters. Cancel these factors, then use the degree-two
projection to recover the highest-root parameter by Frobenius
injectivity. The remaining equation lives on the perpendicular roots.
-/

namespace CharTwo.AffineGroup.Flag.Data.Grade
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Infinite K]
    [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {S C : Finset F.P} {a : F.P}
    (g : d.Grade S a) (p : d.RootGroups) (r : d.Root a) {f v w : G.lie}

include g

theorem bottom_correction (hf : F.T.Weight (-a) f) (hv : v ∈ d.middle a) (c z : K) :
    c • localAd (r.plus.u z) f + v - c • f ∈ d.nonnegative a := by
  have h₀ : r.plus.term f 1 ∈ d.nonnegative a :=
    d.grade_mem (toral_weight r hf) (by rw [zero_pair])
  have h₂ : r.plus.term f 2 ∈ d.nonnegative a :=
    d.grade_mem (top_weight r hf) (by rw [g.two];decide)
  rw [g.quadratic r hf,add_assoc,smul_add,add_assoc,add_sub_cancel_left]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h₀) (Submodule.smul_mem _ _ h₂)))
    (d.grades_mono (by intro m hm;omega) hv)

theorem middle_cancel (hf : F.T.Weight (-a) f) (hn : f ≠ 0) (hv : v ∈ d.middle a)
    (hw : w ∈ d.middle a) {c z t : K} (hc : c ≠ 0)
    (h : c • localAd (r.plus.u z) f + v = c • localAd (r.plus.u t) f + w) :
    z = t ∧ v = w := by
  have he := congrArg (d.weightProj a) h
  have h₂ : Lattice.pair a (d.coroot a) ≠ 0 := by rw [g.two];decide
  rw [map_add,map_add,map_smul,map_smul,hv a h₂,hw a h₂,add_zero,add_zero] at he
  obtain rfl := g.top_detect r hf hn (smul_right_injective G.lie hc he)
  exact ⟨rfl,add_left_cancel h⟩

theorem compare (hf : F.T.Weight (-a) f) (hn : f ≠ 0)
    {l : List ↥d.roots} (hl : ∀ i ∈ l, One d S a i) (hd : l.Nodup)
    (ha : ∀ i ∈ l, p.arrow f i ≠ 0)
    (hv : v ∈ d.middle a) (hw : w ∈ d.middle a)
    {z t : ↥d.roots → K} {c e y u : K} (hc : c ≠ 0)
    (h : localAd (p.factors l z) (c • localAd (r.plus.u y) f + v) =
      localAd (p.factors l t) (e • localAd (r.plus.u u) f + w)) :
    c = e ∧ (∀ i ∈ l, z i = t i) ∧ y = u ∧ v = w := by
  obtain ⟨hce,hzt⟩ := g.low_compare p hf hn hl hd ha
    (g.bottom_correction r hf hv c y) (g.bottom_correction r hf hw e u)
    (z := z) (t := t) hc (by rw [add_sub_cancel,add_sub_cancel];exact h)
  refine ⟨hce,hzt,?_⟩
  rw [← hce,← p.factors_congr hzt] at h
  exact g.middle_cancel r hf hn hv hw hc ((localAdEquiv _).injective h)

def idx : ↥d.roots := ⟨a,g.root⟩

theorem split {l q : List ↥d.roots} (hq : ∀ i ∈ q, i.val ∈ d.perp S a)
    (hC : C ⊆ d.perp S a) (z : ↥d.roots → K) (s : F.P → Kˣ) :
    localAd (p.factors (l ++ g.idx :: q) z) (p.partialSum (insert a C) s) =
      localAd (p.factors l z)
        ((s a : K) • localAd ((p.root a g.root).plus.u (z g.idx)) (p.vectors a) +
          localAd (p.factors q z) (p.partialSum C s)) := by
  have ha : a ∉ C := by
    intro ha
    have he := (Finset.mem_filter.mp (hC ha)).2
    rw [g.two] at he
    contradiction
  have he : p.factors (l ++ g.idx :: q) z = p.factors l z *
      ((p.root a g.root).plus.u (z g.idx) * p.factors q z) := by
    rw [RootGroups.factors,List.map_append,List.prod_append]
    rfl
  have hv := g.perp_factors p (p.root _ g.root) hq z (g.perp_sum p (p.root _ g.root) hC s)
  rw [he,localAd_mul,localAd_mul,show p.partialSum (insert a C) s =
      (s a : K) • p.vectors a + p.partialSum C s by
        rw [RootGroups.partialSum,Finset.sum_insert ha];rfl,
    map_add (localAd (p.factors q z)),map_smul (localAd (p.factors q z)),
    g.perp_factors_bottom p hq z (p.vectors_weight g.root),
    map_add (localAd ((p.root a g.root).plus.u _)),
    map_smul (localAd ((p.root a g.root).plus.u _)),hv.2]

theorem step (hp : ∀ a (ha : a ∈ d.roots), (p.root a ha).plus.vector ≠ 0)
    (hm : ∀ a (ha : a ∈ d.roots), (p.root a ha).minus.vector ≠ 0)
    {l q : List ↥d.roots} (hl : ∀ i ∈ l, One d S a i) (hd : l.Nodup)
    (hq : ∀ i ∈ q, i.val ∈ d.perp S a) (hC : C ⊆ d.perp S a)
    {z t : ↥d.roots → K} {s u : F.P → Kˣ}
    (h : localAd (p.factors (l ++ g.idx :: q) z) (p.partialSum (insert a C) s) =
      localAd (p.factors (l ++ g.idx :: q) t) (p.partialSum (insert a C) u)) :
    s a = u a ∧ (∀ i ∈ l, z i = t i) ∧ z g.idx = t g.idx ∧
      localAd (p.factors q z) (p.partialSum C s) = localAd (p.factors q t) (p.partialSum C u) := by
  let r' := p.root _ g.root
  rw [g.split p hq hC,g.split p hq hC] at h
  obtain ⟨he,h'⟩ := g.compare p r' (p.vectors_weight g.root)
    (by rw [p.vectors_eq g.root];exact hm _ g.root) hl hd
    (fun i hi => g.arrow_ne p hp (hl i hi))
    (g.perp_factors p r' hq z (g.perp_sum p r' hC s)).1
    (g.perp_factors p r' hq t (g.perp_sum p r' hC u)).1
    (z := z) (t := t) (Units.ne_zero (s a)) h
  exact ⟨Units.ext he,h'⟩
end
end CharTwo.AffineGroup.Flag.Data.Grade
