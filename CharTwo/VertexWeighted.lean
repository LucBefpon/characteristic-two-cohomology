import CharTwo.VertexAnyRegular
import CharTwo.VertexFreeCoordinates

/-!
# Čech vanishing with parameters of arbitrary positive degree

For the enlarged cover the denominators can have different degrees.
The projection onto a fixed internal degree uses the sum of their
degrees on the face. This allows an arbitrary homogeneous polynomial
basis to compute the Čech groups on the original quadratic cover.
-/

noncomputable section
namespace CharTwo.Vertex

open Regular MvPolynomial Stage
set_option autoImplicit false

variable {ι η σ K R B : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    {q : ℤ} {p m : ℕ}

namespace Stage

/-- Internal degree of the numerator in a family of mixed degrees. -/
def faceDegree (u : η → ℕ) (m : ℕ) (q : ℤ) (s : Finset η) : ℤ :=
  q + ((2*m : ℕ) : ℤ) * ∑ i ∈ s, (u i : ℤ)

theorem faceDegree_map (u : η → ℕ) (e : ι ↪ η) (hu : ∀ i, u (e i) = d)
    (s : Finset ι) (m : ℕ) (q : ℤ) :
    faceDegree u m q (s.map e) = q + (d : ℤ)*((2*m : ℕ) : ℤ)*s.card := by
  rw [faceDegree,Finset.sum_map]
  simp only [hu,Finset.sum_const,Int.nsmul_eq_mul]
  ring

/-- Discard the numerator components of the wrong degree on each face. -/
def projectMixed (G : Grading (algebraMap K R) H) (u : η → ℕ)
    (m : ℕ) (q : ℤ) (x : Terms η R) : Terms η R :=
  fun s => G.proj (faceDegree u m q s) (x s)

theorem Column.projectMixed (G : Grading (algebraMap K R) H) (u : η → ℕ)
    (m : ℕ) (q : ℤ) {x : Terms η R} (hx : Column p x) :
    Column p (Stage.projectMixed G u m q x) := by
  intro s hs
  rw [Stage.projectMixed,hx s hs,map_zero]

theorem reindex_projectMixed (G : Grading (algebraMap K R) H)
    (u : η → ℕ) (e : ι ↪ η) (hu : ∀ i, u (e i) = 2)
    {x : Terms η R} (hd : StageDegree H m q (reindex e x)) :
    reindex e (projectMixed G u m q x) = reindex e x := by
  funext s
  rw [reindex_apply,projectMixed,faceDegree_map u e hu]
  exact G.fixed (hd s)

theorem projectMixed_closed [DecidableEq η] {v : η → R} (G : Grading (algebraMap K R) H)
    (u : η → ℕ) (hv : ∀ i, H (u i) (v i)) (q : ℤ)
    {x : Terms η R} (hz : diff (powers v m) x = 0) :
    diff (powers v m) (projectMixed G u m q x) = 0 := by
  funext s
  have hp := congrArg (G.proj (faceDegree u m q s)) (congrFun hz s)
  rw [diff_apply,map_sum,Pi.zero_apply,map_zero] at hp
  rw [diff_apply,Pi.zero_apply,← hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [projectMixed,powers,G.times (G.power (hv i) (2*m))]
  have he : faceDegree u m q s - ((2*m : ℕ) : ℤ)*u i = faceDegree u m q (s.erase i) := by
    rw [faceDegree,← Finset.add_sum_erase s (fun j => (u j : ℤ)) hi,faceDegree]
    ring
  rw [he]

end Stage

namespace Free.Presentation

variable [Fintype σ] [DecidableEq σ] (P : Presentation K H d w r g)

theorem coord_diff (m : ℕ) (x : Terms σ R) (b : B) :
    (fun s => P.coord b (diff (powers r m) x s)) =
      diff (powers X m) (fun s => P.coord b (x s)) := by
  funext s
  rw [diff_apply,map_sum,diff_apply]
  exact Finset.sum_congr rfl fun i _ => P.coord_power b i _ _

variable [Fintype B] [CharP K 2]

include P in
/-- Exactness at a fixed Koszul stage over the parameter family. -/
theorem exact_stage (G : Grading (algebraMap K R) H)
    (hq : 0 < ((p+1 : ℕ) : ℤ) + q) {x : Terms σ R} (hx : Column (p+1) x)
    (hd : ∀ s, H (q + (d : ℤ) * ((2*m : ℕ) : ℤ) * s.card) (x s))
    (hz : diff (powers r m) x = 0) :
    ∃ y, Column p y ∧ x = diff (powers r m) y := by
  have entry (b : B) :
      ∃ f, Column p f ∧ (fun s => P.coord b (x s)) = diff (powers X m) f := by
    have hc : Column (p+1) (fun s => P.coord b (x s)) :=
      fun s hs => (congrArg (P.coord b) (hx s hs)).trans (map_zero _)
    apply weighted_shifted_poly_exact hc (P.bound b) hq (fun s => P.coord_grade G (hd s) b)
    rw [← P.coord_diff,hz]
    exact funext fun s => map_zero _
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice entry
  let y : Terms σ R := fun s => combine (algebraMap K R) r g (fun b => f b s)
  have he (b : B) : (fun s => P.coord b (y s)) = f b :=
    funext fun s => P.coord_combine (fun j => f j s) b
  refine ⟨y,?_,?_⟩
  · intro s hs
    apply P.coord_ext
    intro b
    rw [map_zero]
    exact (congrFun (he b) s).trans ((hf b).1 _ hs)
  funext s
  apply P.coord_ext
  intro b
  have hb := P.coord_diff m y b
  rw [he,← (hf b).2] at hb
  exact (congrFun hb s).symm

include P in
theorem exact_enlarged [Fintype η] [DecidableEq η]
    {v : η → R} (G : Grading (algebraMap K R) H)
    (u : η → ℕ) (hv : ∀ i, H (u i) (v i)) (hu : ∀ i, 0 < u i)
    (e : σ ↪ η) (hev : ∀ i, v (e i) = r i) (heu : ∀ i, u (e i) = d)
    (hq : 0 < ((p+1 : ℕ) : ℤ) + q) {x : Terms η R} (hx : Column (p+1) x)
    (hd : ∀ s, H (faceDegree u m q s) (x s))
    (hz : diff (powers v m) x = 0) :
    ∃ n y, Column p y ∧ scale (powers v n) x = diff (powers v (m+n)) y := by
  have two (a : R) : a+a=0 := by
    rw [← one_smul K a,← add_smul,CharTwo.add_self_eq_zero,zero_smul]
  have hr : Redundant v (Finset.univ.map e) := by
    apply redundant_of_radical
    rw [generated_map e hev]
    exact fun i => P.positive_radical G (hv i) (by exact_mod_cast hu i)
  have he : v ∘ e = r := funext hev
  have hz' := congrArg (reindex e) hz
  rw [reindex_diff,he,map_zero] at hz'
  have hd' (s : Finset σ) :
      H (q + (d : ℤ) * ((2*m : ℕ) : ℤ) * s.card) (reindex e x s) := by
    rw [← faceDegree_map u e heu]
    exact hd _
  obtain ⟨a,ha,hea⟩ := P.exact_stage G hq (hx.reindex e) hd' hz'
  obtain ⟨z,hz'',hez⟩ := column_extension e ha
  refine of_core two hr hx hz ⟨z,hz'',?_⟩
  have hy : reindex e x = reindex e (diff (powers v m) z) := by
    rw [reindex_diff,he,hez,hea]
  intro s hs
  obtain ⟨t,_,rfl⟩ := Finset.subset_map_iff.mp hs
  exact congrFun hy t

open Cover

include P in
/-- Transfer vanishing from arbitrary homogeneous parameters to the
original quadratic cover. -/
theorem primitive [Fintype ι] [DecidableEq ι] {t : ι → R}
    (G : Grading (algebraMap K R) H) (h : DegreeRules t H)
    (hs : ∀ i, r i ∈ (generated t Finset.univ).radical)
    (hq : 0 < ((p+1 : ℕ) : ℤ) + q) {a : Family t}
    (ha : Homogeneous t (ChartDegree t H) (p+1) q a)
    (hz : coboundary t a = 0) :
    ∃ b, (∀ s : Finset ι, s.card ≠ p → b s = 0) ∧ a = coboundary t b := by
  let v : ι ⊕ σ → R := Sum.elim t r
  let u : ι ⊕ σ → ℕ := Sum.elim (fun _ => 2) (fun _ => d)
  let e : ι ↪ ι ⊕ σ := Function.Embedding.inl
  let f : σ ↪ ι ⊕ σ := Function.Embedding.inr
  have hv : ∀ i, H (u i) (v i) := by
    rintro (i|j)
    · exact h.coord i
    exact P.parameter j
  have hu : ∀ i, 0 < u i := by
    rintro (i|j)
    · exact Nat.zero_lt_succ _
    exact P.pos
  have two (z : R) : z+z=0 := by
    rw [← one_smul K z,← add_smul,CharTwo.add_self_eq_zero,zero_smul]
  have hr : Redundant v (Finset.univ.map e) := by
    apply redundant_of_radical
    rw [generated_map e (show ∀ i, v (e i) = t i from fun _ => rfl)]
    rintro (i|j)
    · exact Ideal.le_radical (generator_mem t (Finset.mem_univ i))
    exact hs j
  obtain ⟨m,x,hx,hd,hrep,hz⟩ := lift_cocycle h ha hz
  obtain ⟨n,y,hy,hyz,hye⟩ := extend_ungraded two e hr hx hz
  have hyd : StageDegree H (m+n) q (reindex e y) := by rw [hye];exact hd.scaled h n
  have he := (reindex_projectMixed G u e (fun _ => rfl) hyd).trans hye
  obtain ⟨k,z,hz',hez⟩ := P.exact_enlarged G u hv hu f
    (fun _ => rfl) (fun _ => rfl) hq (hy.projectMixed G u (m+n) q)
    (fun _ => G.homogeneous _ _) (projectMixed_closed G u hv q hyz)
  have ht := congrArg (reindex e) hez
  rw [reindex_scale,he,reindex_diff] at ht
  change scale (powers t k) (scale (powers t n) x) =
    diff (powers t (m+n+k)) (reindex e z) at ht
  have hm := (hrep.scaled n).scaled k
  rw [ht] at hm
  obtain ⟨b,hb⟩ := Represents.exists_cochain t (m+n+k) (reindex e z)
  exact ⟨b,hb.column (hz'.reindex e),hm.unique hb.d⟩

end Free.Presentation
end CharTwo.Vertex
