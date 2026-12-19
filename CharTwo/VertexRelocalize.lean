import CharTwo.VertexCover

/-!
# Localizing the equalizer of a finite principal cover

Let `R` be any commutative ring and `S` the compatible sections on the
union of finitely many principal opens. On every nonempty intersection,
the localization of `S` agrees with the localization of `R`. This proof
uses a uniform choice of denominator power over the finite cover, without
a Noetherian or finite-length assumption. It justifies passing from the
higher Čech columns of `S` to those of `R`.
-/

noncomputable section
namespace CharTwo.Vertex.Cover

set_option autoImplicit false
variable {R ι : Type} [CommRing R] (r : ι → R) {s t : Finset ι}

/-- An element becoming zero after further localization is killed by a
power of the additional denominator. -/
theorem change_zero (hst : s ⊆ t) (x : Chart r s) (hx : change r hst x = 0) :
    ∃ n : ℕ, (loc r s (∏ i ∈ t, r i)) ^ n * x = 0 := by
  obtain ⟨m,a,ha⟩ := exists_num r x
  have h := congrArg (change r hst) ha
  rw [map_mul, hx, zero_mul, change_loc] at h
  obtain ⟨n,hn⟩ := (zero_iff r t a).mp h.symm
  refine ⟨n, ((chart_unit r s).pow m).mul_left_eq_zero.mp ?_⟩
  rw [mul_assoc, ha, ← map_pow, ← map_mul, hn, map_zero]

variable [DecidableEq ι]

/-- Evaluate a section on an intersection indexed by a nonempty set. -/
def onOpen (hs : s.Nonempty) : sections r →+* Chart r s :=
  let i := Classical.choose hs
  let hi : i ∈ s := Classical.choose_spec hs
  (change r (Finset.singleton_subset_iff.mpr hi)).comp
    ((Pi.evalRingHom (fun j => Chart r {j}) i).comp (sections r).val.toRingHom)

theorem onOpen_apply (hs : s.Nonempty) {i : ι} (hi : i ∈ s) (x : sections r) :
    onOpen r hs x = change r (Finset.singleton_subset_iff.mpr hi) (x.val i) :=
  compatible_on r x (Classical.choose_spec hs) hi

@[simp] theorem onOpen_res (hs : s.Nonempty) (a : R) :
    onOpen r hs (res r a) = loc r s a := by
  have hi := Classical.choose_spec hs
  rw [onOpen_apply r _ hi,res_apply,change_loc]

theorem onOpen_change (hs : s.Nonempty) (hst : s ⊆ t) (x : sections r) :
    change r hst (onOpen r hs x) = onOpen r (hs.mono hst) x := by
  have hi := Classical.choose_spec hs
  rw [onOpen_apply r _ hi,onOpen_apply r _ (hst hi),change_change]

omit [DecidableEq ι] in
theorem unit_singleton (i : ι) : IsUnit (loc r {i} (r i)) := by
  have h := chart_unit r {i}
  exact (congrArg (fun x => IsUnit (loc r {i} x)) (Finset.prod_singleton r i)).mp h

theorem onOpen_zero_at (hs : s.Nonempty) (x : sections r) (hx : onOpen r hs x = 0) (j : ι) :
    ∃ n : ℕ, (loc r {j} (∏ i ∈ s, r i)) ^ n * x.val j = 0 := by
  have hst := Finset.subset_insert j s
  have h := onOpen_change r hs hst x
  rw [hx,map_zero,onOpen_apply r _ (Finset.mem_insert_self j s)] at h
  obtain ⟨n,hn⟩ := change_zero r _ _ h.symm
  refine ⟨n,?_⟩
  by_cases hj : j ∈ s
  · rw [Finset.insert_eq_of_mem hj] at hn
    exact hn
  rw [Finset.prod_insert hj,map_mul,mul_pow,mul_assoc] at hn
  exact ((unit_singleton r j).pow n).mul_right_eq_zero.mp hn

variable [Fintype ι]

/-- A single exponent works on all members of the finite cover. -/
theorem onOpen_zero (hs : s.Nonempty) (x : sections r) (hx : onOpen r hs x = 0) :
    ∃ n : ℕ, res r (∏ i ∈ s, r i) ^ n * x = 0 := by
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice (onOpen_zero_at r hs x hx)
  refine ⟨Finset.univ.sup m,?_⟩
  apply Subtype.ext
  funext j
  exact pow_mul_eq_zero_of_le (Finset.le_sup (f := m) (Finset.mem_univ j)) (hm j)

theorem onOpen_eq (hs : s.Nonempty) {x y : sections r} (hx : onOpen r hs x = onOpen r hs y) :
    ∃ n : ℕ, res r (∏ i ∈ s, r i) ^ n * x = res r (∏ i ∈ s, r i) ^ n * y := by
  obtain ⟨n,hn⟩ := onOpen_zero r hs (x-y) (by rw [map_sub,hx,sub_self])
  rw [mul_sub] at hn
  exact ⟨n,sub_eq_zero.mp hn⟩

/-- Localization of sections recovers the chosen chart, in the sense of
Mathlib's universal localization type class. -/
theorem onOpen_isLocalization (hs : s.Nonempty) :
    letI := (onOpen r hs).toAlgebra
    IsLocalization.Away (res r (∏ i ∈ s, r i)) (Chart r s) := by
  let := (onOpen r hs).toAlgebra
  apply IsLocalization.Away.mk
  · change IsUnit (onOpen r hs (res r _))
    rw [onOpen_res]
    exact chart_unit r s
  · intro z
    obtain ⟨m,a,ha⟩ := exists_num r z
    refine ⟨m,res r a,?_⟩
    change z * onOpen r hs (res r _) ^ m = onOpen r hs (res r a)
    rw [onOpen_res,onOpen_res,ha]
  exact fun _ _ h => onOpen_eq r hs h

end CharTwo.Vertex.Cover
