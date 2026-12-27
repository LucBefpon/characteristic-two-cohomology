import CharTwo.VertexParameterBound
import CharTwo.VertexRegularBasis

/-!
# Extending cocycles when the cover is enlarged

If the new functions belong to the radical of the old ideal, every
Koszul-stage cocycle on the original coordinates extends, after a finite
transition, to the larger list. Extend by zero, then remove its differential
using the filtered homotopy. That homotopy vanishes on the original faces.
A projection on homogeneous numerators recovers the required degree.
-/

noncomputable section
namespace CharTwo.Vertex.Stage

open Regular
set_option autoImplicit false

variable {ι η K R : Type} [Field K] [CommRing R] {κ : K →+* R}
    {H : ℤ → R → Prop} {q : ℤ} {m p : ℕ} {v : η → R} {J : Finset η}

/-- Having the same radical is sufficient for denominator redundancy. -/
theorem redundant_of_radical [Fintype η]
    (h : ∀ i, v i ∈ (generated v J).radical) : Redundant v J := by
  intro m
  let I := generated (powers v m) J
  have hI : generated v J ≤ I.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨2*m,generator_mem (powers v m) hi⟩
  have hrad := (Ideal.radical_mono hI).trans (Ideal.radical_idem _).le
  obtain ⟨d,hd⟩ := Classical.axiomOfChoice fun i => hrad (h i)
  let n := Finset.univ.sup d
  refine ⟨n,fun i _ => ?_⟩
  have hi : d i ≤ n := Finset.le_sup (f := d) (Finset.mem_univ i)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show d i ≤ 2*n by omega)
  rw [powers,hk,pow_add]
  exact Ideal.mul_mem_right _ _ (hd i)

/-- Restriction along an inclusion of the index sets. -/
def reindex (e : ι ↪ η) : Terms η R →+ Terms ι R :=
  AddMonoidHom.mk' (fun x s => x (s.map e)) fun _ _ => rfl

theorem reindex_apply (e : ι ↪ η) (x : Terms η R) (s : Finset ι) :
    reindex e x s = x (s.map e) := rfl

theorem Column.reindex (e : ι ↪ η) {x : Terms η R} (hx : Column p x) :
    Column p (Stage.reindex e x) := fun _ hs => hx _ (by rwa [Finset.card_map])

theorem column_extension (e : ι ↪ η) {x : Terms ι R} (hx : Column p x) :
    ∃ y : Terms η R, Column p y ∧ reindex e y = x := by
  let y : Terms η R := Function.extend (Finset.map e) x 0
  refine ⟨fun s => if s.card = p then y s else 0,fun s hs => ite_eq_right hs,?_⟩
  funext s
  rw [reindex_apply,Finset.card_map]
  by_cases hs : s.card = p
  · rw [ite_eq_left hs]
    exact (Finset.map_injective e).extend_apply x 0 s
  rw [ite_eq_right hs,hx _ hs]

theorem reindex_scale (e : ι ↪ η) (v : η → R) (m : ℕ) (x : Terms η R) :
    reindex e (scale (powers v m) x) = scale (powers (v ∘ e) m) (reindex e x) := by
  funext s
  rw [reindex_apply,scale_apply,Finset.prod_map,scale_apply]
  rfl

/-- The homogeneous numerator of internal degree `q` in a fixed stage. -/
def projectStage (G : Grading κ H) (m : ℕ) (q : ℤ) (x : Terms η R) : Terms η R :=
  fun s => G.proj (q + 2 * ((2*m : ℕ) : ℤ) * s.card) (x s)

theorem stage_homogeneous (G : Grading κ H) (m : ℕ) (q : ℤ) (x : Terms η R) :
    StageDegree H m q (projectStage G m q x) := fun _ => G.homogeneous _ _

theorem Column.projectStage (G : Grading κ H) (m : ℕ) (q : ℤ) {x : Terms η R}
    (hx : Column p x) : Column p (Stage.projectStage G m q x) := by
  intro s hs
  rw [Stage.projectStage,hx s hs,map_zero]

theorem reindex_projectStage (G : Grading κ H) (e : ι ↪ η) {x : Terms η R}
    (hd : StageDegree H m q (reindex e x)) :
    reindex e (projectStage G m q x) = reindex e x := by
  funext s
  rw [reindex_apply,projectStage,Finset.card_map]
  exact G.fixed (hd s)

variable [DecidableEq η]

theorem projectStage_closed (G : Grading κ H) (h : DegreeRules v H) (q : ℤ)
    {x : Terms η R} (hz : diff (powers v m) x = 0) :
    diff (powers v m) (projectStage G m q x) = 0 := by
  funext s
  have hp := congrArg (G.proj (q + 2 * ((2*m : ℕ) : ℤ) * s.card)) (congrFun hz s)
  rw [diff_apply,map_sum,Pi.zero_apply,map_zero] at hp
  rw [diff_apply,Pi.zero_apply,← hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [projectStage,powers,G.times (h.pow i (2*m))]
  have he : (s.erase i).card + 1 = s.card := by
    rw [Finset.card_erase_of_mem hi]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i,hi⟩)
  rw [← he,Nat.cast_add,Nat.cast_one,mul_add,mul_one,← add_assoc,add_sub_cancel_right]

variable [Fintype ι]

theorem low_iff_reindex (e : ι ↪ η) {x : Terms η R} :
    Low (Finset.univ.map e) 1 x ↔ reindex e x = 0 := by
  constructor
  · intro h
    funext s
    have hs : s.map e ⊆ Finset.univ.map e := Finset.map_subset_map.mpr (Finset.subset_univ _)
    exact h _ (by rw [Finset.sdiff_eq_empty_iff_subset.mpr hs,Finset.card_empty];decide)
  intro h s hs
  obtain ⟨t,_,rfl⟩ := Finset.subset_map_iff.mp (Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs))))
  exact congrFun h t

variable [DecidableEq ι]

omit [Fintype ι] in
theorem reindex_diff (e : ι ↪ η) (v : η → R) (m : ℕ) (x : Terms η R) :
    reindex e (diff (powers v m) x) = diff (powers (v ∘ e) m) (reindex e x) := by
  funext s
  rw [reindex_apply,diff_apply,Finset.sum_map,diff_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reindex_apply,Finset.map_erase]
  rfl

variable [Fintype η]

/-- A redundant enlargement of the cover admits cocycle extensions
after a finite transition. The new functions can have arbitrary degrees. -/
theorem extend_ungraded (two : ∀ a : R, a+a=0)
    (e : ι ↪ η) (hr : Redundant v (Finset.univ.map e))
    {x : Terms ι R} (hx : Column p x) (hz : diff (powers (v ∘ e) m) x = 0) :
    ∃ n y, Column p y ∧ diff (powers v (m+n)) y = 0 ∧
      reindex e y = scale (powers (v ∘ e) n) x := by
  obtain ⟨z,hz',he⟩ := column_extension e hx
  have hl : Low (Finset.univ.map e) 1 (diff (powers v m) z) := by
    rw [low_iff_reindex,reindex_diff,he,hz]
  obtain ⟨n,b,hb,hlb,heb⟩ := eventually_exact two hr (Fintype.card η)
    (by omega) (by omega) (hz'.d _) (diff_sq two _ _) hl
  let y := scale (powers v n) z - b
  have hy : Column p y := (hz'.scaled _).sub hb
  have hyz : diff (powers v (m+n)) y = 0 := by
    unfold y
    rw [map_sub,← scale_diff_powers,heb,sub_self]
  have hye : reindex e y = scale (powers (v ∘ e) n) x := by
    unfold y
    rw [map_sub,reindex_scale,he,(low_iff_reindex _).mp hlb,sub_zero]
  exact ⟨n,y,hy,hyz,hye⟩

/-- Extend a closed cochain in a specified homogeneous degree along a
redundant enlargement. No lowered level is reintroduced. -/
theorem extend_cocycle (two : ∀ a : R, a+a=0) (G : Grading κ H)
    (h : DegreeRules v H) (e : ι ↪ η) (hr : Redundant v (Finset.univ.map e))
    {x : Terms ι R} (hx : Column p x) (hd : StageDegree H m q x)
    (hz : diff (powers (v ∘ e) m) x = 0) :
    ∃ n y, Column p y ∧ StageDegree H (m+n) q y ∧
      diff (powers v (m+n)) y = 0 ∧ reindex e y = scale (powers (v ∘ e) n) x := by
  obtain ⟨n,y,hy,hyz,hye⟩ := extend_ungraded two e hr hx hz
  have hzv : DegreeRules (v ∘ e) H := ⟨h.zero,h.one,h.mul,fun i => h.coord (e i)⟩
  have hyd : StageDegree H (m+n) q (reindex e y) := by rw [hye];exact hd.scaled hzv n
  exact ⟨n,_,hy.projectStage G _ _,stage_homogeneous _ _ _ _,projectStage_closed G h q hyz,
    (reindex_projectStage G e hyd).trans hye⟩

/-- Compute a homogeneous Čech primitive on the original coordinates, using
a free parameter basis indexed by any subset of the larger family. -/
theorem Parameters.refined {B : Type} [Fintype B] [CharP K 2]
    (A : Parameters K B v H J) (G : Grading κ H) (h : DegreeRules v H)
    (e : ι ↪ η) (hr : Redundant v (Finset.univ.map e))
    (hq : 0 < ((p+1 : ℕ) : ℤ) + q) {a : Cover.Family (v ∘ e)}
    (ha : Cover.Homogeneous (v ∘ e) (ChartDegree (v ∘ e) H) (p+1) q a)
    (hz : Cover.coboundary (v ∘ e) a = 0) :
    ∃ b, (∀ s : Finset ι, s.card ≠ p → b s = 0) ∧ a = Cover.coboundary (v ∘ e) b := by
  have hv : DegreeRules (v ∘ e) H := ⟨h.zero,h.one,h.mul,fun i => h.coord (e i)⟩
  obtain ⟨m,x,hx,hd,hrep,hz⟩ := lift_cocycle hv ha hz
  obtain ⟨n,y,hy,hdy,hzy,he⟩ := extend_cocycle A.twice G h e hr hx hd hz
  obtain ⟨k,z,hz',hez⟩ := of_core A.twice (A.redundant h) hy hzy (A.core hq hy hdy hzy)
  have ht := congrArg (reindex e) hez
  rw [reindex_scale,he,reindex_diff] at ht
  have hm := (hrep.scaled n).scaled k
  rw [ht] at hm
  obtain ⟨b,hb⟩ := Represents.exists_cochain (v ∘ e) (m+n+k) (reindex e z)
  exact ⟨b,hb.column (hz'.reindex e),hm.unique hb.d⟩

end CharTwo.Vertex.Stage
