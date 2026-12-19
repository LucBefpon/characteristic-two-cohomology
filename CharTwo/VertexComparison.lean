import CharTwo.VertexChartGrade

/-!
# Comparing the two Čech complexes

The ordinary Čech complex of the cohomology ring is written using its
actual localized rings. For each column and each integer internal degree,
vanishing in this ordinary Čech complex is equivalent to exactness after
first taking vertical cohomology in the Laurent double complex.
-/

noncomputable section
namespace CharTwo.Vertex

open Frontier Cover

set_option autoImplicit false

variable {ι K : Type} [Field K] [CharP K 2] (D : Differential K (Poly ι K))

abbrev Cochain := Family (squareClass D)

abbrev cob [DecidableEq ι] : Cochain D →+ Cochain D := coboundary (squareClass D)

/-- Homogeneous augmented Čech cochains of column `p` and internal degree
`q` on the cohomology ring. Column zero is indexed by the empty subset. -/
def CoGrade (p : ℕ) (q : ℤ) (a : Cochain D) : Prop :=
  ∀ s, LocalHom D s q (a s) ∧ (s.card ≠ p → a s = 0)

/-- A row of localized cycles and the corresponding cochain of classes. -/
def RepRow (x : Row ι K) (a : Cochain D) : Prop := ∀ s, Rep D s (x s) (a s)

variable {D} {x y : Row ι K} {a b : Cochain D} {p : ℕ} {n q : ℤ}

theorem RepRow.unique (hx : RepRow D x a) (hy : RepRow D x b) : a = b :=
  funext fun s => (hx s).unique (hy s)

theorem RepRow.sub (hx : RepRow D x a) (hy : RepRow D y b) : RepRow D (x-y) (a-b) :=
  fun s => (hx s).sub (hy s)

theorem RepRow.add (hx : RepRow D x a) (hy : RepRow D y b) : RepRow D (x+y) (a+b) :=
  fun s => (hx s).add (hy s)

theorem repRow_zero (D : Differential K (Poly ι K)) : RepRow D 0 0 := fun s => rep_zero D s

theorem repRow_of_cochain (a : Cochain D) : ∃ x, RepRow D x a :=
  Classical.axiomOfChoice fun s => rep_of_local D (a s)

theorem RepRow.horizontal [DecidableEq ι] (hx : RepRow D x a) :
    RepRow D (hor x) (cob D a) := by
  intro s
  rw [hor_apply, cob, coboundary_apply]
  exact Rep.sum s fun i _ => (hx _).change (Finset.erase_subset i s)

/-- The signless Čech operator squares to zero, including when some of
the localizations are zero rings. -/
theorem cob_square [DecidableEq ι] (a : Cochain D) : cob D (cob D a) = 0 := by
  obtain ⟨x,hx⟩ := repRow_of_cochain a
  have hm := hx.horizontal.horizontal
  rw [hor_sq] at hm
  exact hm.unique (repRow_zero D)

variable [Fintype ι]

theorem RepRow.vertical (hx : RepRow D x a) : ver D x = 0 :=
  funext fun s => (hx s).cycle

theorem RepRow.coGrade (hx : RepRow D x a) (hg : grade p n x) :
    CoGrade D p (n-p) a := by
  intro s
  refine ⟨(hx s).hom (hg s).2.1,fun hp => ?_⟩
  have h := hx s
  rw [(hg s).2.2 hp] at h
  exact h.unique (rep_zero D s)

theorem repRow_of_cycles (hg : grade p n x) (hc : ver D x = 0) :
    ∃ a, RepRow D x a :=
  Classical.axiomOfChoice fun s =>
    rep_of_cycle (D := D) (hg s).1 (congrFun hc s)

theorem CoGrade.lift (hg : CoGrade D p (n-p) a) :
    ∃ x, grade p n x ∧ RepRow D x a := by
  have h (s : Finset ι) : ∃ f, Rep D s f (a s) ∧ Pure (n-p) f ∧ (s.card ≠ p → f = 0) := by
    by_cases hs : s.card = p
    · obtain ⟨f,hf,hp⟩ := localHom_iff.mp (hg s).1
      exact ⟨f,hf,hp,fun hn => (hn hs).elim⟩
    rw [(hg s).2 hs]
    exact ⟨0,rep_zero D s,fun _ he => (he rfl).elim,fun _ => rfl⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  exact ⟨f,fun s => ⟨(hf s).1.on_chart,(hf s).2⟩,fun s => (hf s).1⟩

theorem repRow_ver (D : Differential K (Poly ι K)) (hg : grade p n x) :
    RepRow D (ver D x) 0 := fun s => rep_delta D (hg s).1

theorem RepRow.boundary (h : Quadratic D) (hx : RepRow D x 0) (hg : grade p n x) :
    ∃ w, grade p (n-1) w ∧ x = ver D w := by
  have ha (s : Finset ι) :
      ∃ w, On s w ∧ Pure (n-1-p) w ∧ (s.card ≠ p → w = 0) ∧ x s = delta D w := by
    by_cases hc : s.card = p
    · obtain ⟨w,hw,he⟩ := rep_zero_iff.mp (hx s)
      refine ⟨part (n-1-p) w,hw.part_mem _,pure_part _ _,fun hn => (hn hc).elim,?_⟩
      rw [h.delta_part,show n - 1 - (p : ℤ) + 1 = n - p by omega,← he,(hg s).2.1.part_self]
    exact ⟨0,fun _ he => (he rfl).elim,fun _ he => (he rfl).elim,fun _ => rfl,
      by rw [(hg s).2.2 hc, map_zero]⟩
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice ha
  exact ⟨w,fun s => ⟨(hw s).1,(hw s).2.1,(hw s).2.2.1⟩,
    funext fun s => (hw s).2.2.2⟩

variable [DecidableEq ι]

theorem CoGrade.cob_mem (hg : CoGrade D p q a) : CoGrade D (p+1) q (cob D a) := by
  have hg' : CoGrade D p (q+p-p) a := by rw [add_sub_cancel_right]; exact hg
  obtain ⟨x,hx,hr⟩ := hg'.lift
  have hf := hr.horizontal.coGrade (hor_grade hx)
  rw [show q + (p : ℤ) + 1 - ((p + 1 : ℕ) : ℤ) = q by omega] at hf
  exact hf

/-- Vanishing in a positive column of the augmented Čech complex of
`D.H` on the square classes. The column index is `p+1`. -/
def Vanishes (D : Differential K (Poly ι K)) (p : ℕ) (q : ℤ) : Prop :=
  ∀ a, CoGrade D (p+1) q a → cob D a = 0 →
    ∃ b, CoGrade D p q b ∧ a = cob D b

/-- Vanishing in column zero of the augmented Čech complex. -/
def AugmentInjective (D : Differential K (Poly ι K)) (q : ℤ) : Prop :=
  ∀ a, CoGrade D 0 q a → cob D a = 0 → a = 0

/-- Exactly the positive-total-degree region of the higher-column input
in equation (highcolumns) of the manuscript. -/
def HighColumns (D : Differential K (Poly ι K)) : Prop :=
  ∀ (p : ℕ) (q : ℤ), 0 < ((p+2 : ℕ) : ℤ) + q → Vanishes D (p+1) q

theorem vanishes_iff_column (h : Quadratic D) (p : ℕ) (n : ℤ) :
    Vanishes D p (n - (p+1 : ℕ)) ↔ Cech.column grade hor (ver D) p n := by
  constructor
  · rintro hv x hg hx ⟨y,hy,he⟩
    obtain ⟨a,ha⟩ := repRow_of_cycles hg hx
    have hc := ha.horizontal
    rw [he] at hc
    have ha0 := hc.unique (repRow_ver D hy)
    obtain ⟨b,hb,hE⟩ := hv a (ha.coGrade hg) ha0
    rw [show n - ((p+1 : ℕ) : ℤ) = n-1-p by omega] at hb
    obtain ⟨z,hz,hr⟩ := hb.lift
    have hw := ha.sub hr.horizontal
    rw [hE, sub_self] at hw
    have hh := hor_grade hz
    rw [sub_add_cancel] at hh
    obtain ⟨w,hgw,hew⟩ := hw.boundary h ((grid h).sub hg hh)
    exact ⟨z,w,hz,hr.vertical,hgw,sub_eq_iff_eq_add'.mp hew⟩
  intro hc a hg ha
  obtain ⟨x,hx,hr⟩ := hg.lift
  have hm := hr.horizontal
  rw [ha] at hm
  obtain ⟨y,hy,he⟩ := hm.boundary h (hor_grade hx)
  rw [add_sub_cancel_right] at hy
  obtain ⟨z,w,hz,vz,hw,he'⟩ := hc x hx hr.vertical ⟨y,hy,he⟩
  obtain ⟨b,hb⟩ := repRow_of_cycles hz vz
  have hb' := hb.coGrade hz
  rw [show n-1-(p : ℤ) = n - ((p+1 : ℕ) : ℤ) by omega] at hb'
  have hr' := hb.horizontal.add (repRow_ver D hw)
  rw [← he', add_zero] at hr'
  exact ⟨b,hb',hr.unique hr'⟩

theorem augment_iff_first (h : Quadratic D) (n : ℤ) :
    AugmentInjective D n ↔ Cech.first grade hor (ver D) n := by
  constructor
  · rintro hv x hg hx ⟨y,hy,he⟩
    obtain ⟨a,ha⟩ := repRow_of_cycles hg hx
    have hc := ha.horizontal
    rw [he] at hc
    have ha0 := hc.unique (repRow_ver D hy)
    have hm := ha.coGrade hg
    rw [Nat.cast_zero,sub_zero] at hm
    rw [hv a hm ha0] at ha
    exact ha.boundary h hg
  intro hc a hg ha
  have hg' : CoGrade D 0 (n - (0 : ℕ)) a := by simpa using hg
  obtain ⟨x,hx,hr⟩ := hg'.lift
  have hm := hr.horizontal
  rw [ha] at hm
  obtain ⟨y,hy,he⟩ := hm.boundary h (hor_grade hx)
  rw [add_sub_cancel_right] at hy
  obtain ⟨w,hw,hE⟩ := hc x hx hr.vertical ⟨y,hy,he⟩
  rw [hE] at hr
  exact hr.unique (repRow_ver D hw)

theorem highColumns_iff_upper (h : Quadratic D) :
    HighColumns D ↔ Cech.upper grade hor (ver D) := by
  constructor
  · intro hv p n hn
    exact (vanishes_iff_column h _ _).mp (hv p _ (by omega))
  intro hu p q hq
  have hh := (vanishes_iff_column h (p+1) _).mpr (hu p _ hq)
  rw [add_sub_cancel_left] at hh
  exact hh

/-- Elimination of the two possible vertex errors in positive total
degrees, now for the Čech complex of the cohomology ring itself. -/
theorem two_columns (h : Quadratic D) (hu : HighColumns D) :
    (∀ q : ℤ, 0 < q → AugmentInjective D q) ∧
    (∀ q : ℤ, 0 ≤ q → Vanishes D 0 q) := by
  have hv := (highColumns_iff_upper h).mp hu
  constructor
  · exact fun q hq => (augment_iff_first h q).mpr (exclusion h hv q hq).1
  intro q hq
  have hm := (vanishes_iff_column h 0 (q+1)).mpr (exclusion h hv (q+1) (by omega)).2
  rw [show q + 1 - ((0+1 : ℕ) : ℤ) = q by omega] at hm
  exact hm

end CharTwo.Vertex
