import CharTwo.VertexVertical

/-!
# The finite-width Čech double complex

A row consists of finite Laurent polynomials indexed by subsets of the
variables. The horizontal differential is the signless Čech differential.
The vertical differential is the localization of the quadratic derivation.
The grades use **total** degree in their second argument. We transport the
Laurent contraction from `Frontier.Cech` onto these finite-support rows.
-/

noncomputable section

namespace CharTwo.Vertex

open Frontier

set_option autoImplicit false

abbrev Row (ι K : Type) [Field K] := Finset ι → Laurent ι K

variable {ι K : Type} [Field K]

/-- Change from a family of Laurent polynomials to coefficient arrays. -/
def array : Row ι K →+ Cech.Coeff K ι :=
  AddMonoidHom.mk' (fun x e s => x s e) (by intro x y; rfl)

theorem array_inj : Function.Injective (array (ι := ι) (K := K)) := by
  intro x y h
  exact funext fun s => Finsupp.ext fun e => congrFun (congrFun h e) s

variable [Fintype ι]

/-- Entries outside column `p` vanish. All others have internal degree
`n-p` and support allowed by the corresponding chart. -/
def grade (p : ℕ) (n : ℤ) (x : Row ι K) : Prop :=
  ∀ s, On s (x s) ∧ Pure (n-p) (x s) ∧ (s.card ≠ p → x s = 0)

theorem grade_iff {p : ℕ} {n : ℤ} {x : Row ι K} :
    grade p n x ↔ Cech.laurent K ι p n (array x) := by
  classical
  constructor
  · intro h
    refine ⟨⟨Finset.univ.biUnion (fun s => (x s).support), ?_⟩, ?_⟩
    · intro e s he
      exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ s,Finsupp.mem_support_iff.mpr he⟩
    intro e s he
    have he' : x s e ≠ 0 := he
    obtain ⟨hs,hd,hc⟩ := h s
    refine ⟨?_,?_, hs he'⟩
    · by_contra hn
      exact he' (by rw [hc hn]; rfl)
    rw [hd he', sub_add_cancel]
  · intro h s
    have entry (e : ι → ℤ) (he : x s e ≠ 0) := h.2 e s he
    refine ⟨fun _ he => (entry _ he).2.2, ?_, ?_⟩
    · intro e he
      exact eq_sub_of_add_eq (entry e he).2.1
    · intro hs
      refine Finsupp.ext fun e => ?_
      change x s e = 0
      by_contra he
      exact hs (entry e he).1

theorem chart_row {p : ℕ} {n : ℤ} {f : Cech.Coeff K ι}
    (hf : Cech.laurent K ι p n f) : ∃ x : Row ι K, grade p n x ∧ array x = f := by
  obtain ⟨T,hT⟩ := hf.1
  let x : Row ι K := fun s => Finsupp.onFinset T (fun e => f e s) (fun e he => hT e s he)
  have hx : array x = f := by
    funext e s
    rfl
  exact ⟨x, grade_iff.mpr (hx.symm ▸ hf), hx⟩

variable [DecidableEq ι]

/-- Čech differential, including the augmentation from the empty subset. -/
def hor : Row ι K →+ Row ι K :=
  AddMonoidHom.mk' (fun x s => ∑ i ∈ s, x (s.erase i)) (by
    intro x y
    funext s
    exact Finset.sum_add_distrib)

omit [Fintype ι] in
theorem hor_apply (x : Row ι K) (s : Finset ι) :
    hor x s = ∑ i ∈ s, x (s.erase i) := rfl

omit [Fintype ι] in
theorem array_hor (x : Row ι K) : array (hor x) = Cech.horizontal K ι (array x) := by
  funext e s
  exact Finsupp.finsetSum_apply _ _ _

theorem hor_grade {p : ℕ} {n : ℤ} {x : Row ι K} (hx : grade p n x) :
    grade (p+1) (n+1) (hor x) := by
  rw [grade_iff, array_hor]
  exact Cech.up_degree (grade_iff.mp hx)

variable [CharP K 2]

omit [Fintype ι] in
theorem hor_sq (x : Row ι K) : hor (hor x) = 0 := by
  apply array_inj
  rw [array_hor, array_hor, Cech.horizontal_square, map_zero]

/-- Positive total degrees have no horizontal cohomology in *any* column,
including the top. -/
theorem hor_exact {p : ℕ} {n : ℤ} {x : Row ι K} (hn : 0 < n)
    (hx : grade (p+1) n x) (hz : hor x = 0) :
    ∃ y, grade p (n-1) y ∧ x = hor y := by
  have hx' := grade_iff.mp hx
  obtain ⟨y,hy,he⟩ := chart_row (Cech.down_degree hx')
  refine ⟨y,hy,array_inj ?_⟩
  rw [array_hor, he]
  exact Cech.lift hn hx' (by rw [← array_hor, hz, map_zero])

theorem hor_start {n : ℤ} {x : Row ι K} (hn : 0 < n) (hx : grade 0 n x)
    (hz : hor x = 0) : x = 0 := by
  have hx' := grade_iff.mp hx
  have h := Cech.lift hn hx' (by rw [← array_hor, hz, map_zero])
  rw [Cech.down_start hx', map_zero] at h
  exact array_inj (h.trans (map_zero array).symm)

variable (D : Differential K (Poly ι K))

/-- On each chart, apply the actual localized polynomial differential. -/
def ver : Row ι K →+ Row ι K :=
  AddMonoidHom.mk' (fun x s => delta D (x s)) (by
    intro x y
    funext s
    exact map_add (delta D) _ _)

omit [DecidableEq ι] in
theorem ver_apply (x : Row ι K) (s : Finset ι) :
    ver D x s = delta D (x s) := rfl

omit [DecidableEq ι] in
theorem ver_sq (x : Row ι K) : ver D (ver D x) = 0 :=
  funext fun _ => delta_sq D _

theorem ver_hor (x : Row ι K) : ver D (hor x) = hor (ver D x) := by
  funext s
  rw [ver_apply, hor_apply, map_sum]
  rfl

variable {D}

omit [DecidableEq ι] in
theorem ver_grade (h : Quadratic D) {p : ℕ} {n : ℤ} {x : Row ι K}
    (hx : grade p n x) : grade p (n+1) (ver D x) := by
  intro s
  obtain ⟨hs,hd,hc⟩ := hx s
  rw [ver_apply, show n+1-(p : ℤ)=n-p+1 by omega]
  exact ⟨hs.delta_mem D, hd.delta_pure h, fun hn => by rw [hc hn, map_zero]⟩

/-- All the hypotheses of the bounded double complex chase except the
higher-column vanishing follow from quadraticity and the polynomial DGA. -/
theorem grid (h : Quadratic D) :
    Cech.Grid (Fintype.card ι) grade hor (ver D) where
  zero := fun p n => grade_iff.mpr (by rw [map_zero]; exact Cech.zero p n)
  sub := fun hx hy => grade_iff.mpr (by
    rw [map_sub]
    exact Cech.sub (grade_iff.mp hx) (grade_iff.mp hy))
  stop := fun hx hp => array_inj ((Cech.bounded (grade_iff.mp hx) hp).trans (map_zero array).symm)
  horizontal := hor_grade
  vertical := ver_grade h
  hsquare := hor_sq
  vsquare := ver_sq D
  commute := ver_hor D
  start := hor_start
  exact := hor_exact

theorem exclusion (h : Quadratic D) (hu : Cech.upper grade hor (ver D))
    (n : ℤ) (hn : 0 < n) :
    Cech.first grade hor (ver D) n ∧ Cech.column grade hor (ver D) 0 n :=
  Cech.solution _ _ _ _ _ (grid h) hu n hn

end CharTwo.Vertex
