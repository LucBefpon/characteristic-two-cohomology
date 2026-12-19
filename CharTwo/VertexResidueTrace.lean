import CharTwo.VertexKoszulChain
import CharTwo.VertexWeightedSystem

/-!
# An ungraded perfect multiplication trace and its homogeneous top part

The multiplier from the Koszul argument transfers a trace on the
smaller ideal quotient. For any connected positive grading making
the new generators homogeneous, taking the top component of the
trace preserves nondegeneracy.
-/

noncomputable section
namespace CharTwo.Vertex.Regular

open Stage.Residue Free
set_option autoImplicit false

variable {ι K R : Type} [Field K] [CommRing R] [Algebra K R] {L : Ideal R}
    {r : ι → R} {H : ℤ → R → Prop} {d q : ℤ} {x : R}

/-- A multiplication trace on a residue ring, without a choice of grading. -/
def Perfect (K : Type) [Field K] [Algebra K R] (I : Ideal R) : Prop :=
  ∃ f : R →ₗ[K] K, (∀ x ∈ I, f x = 0) ∧ (∀ x, (∀ y, f (x*y) = 0) → x ∈ I)

theorem Perfect.change [CharP R 2] [Fintype ι] [DecidableEq ι]
    (h : Sequence r L ⊥ (Fintype.card ι)) (hf : Perfect K L) :
    Perfect K (generated r Finset.univ) := by
  obtain ⟨z,hz⟩ := h.multiplier
  obtain ⟨f,hf,hd⟩ := hf
  let t : R →ₗ[K] K := {
    toFun x := f (x*z)
    map_add' x y := by rw [add_mul,map_add]
    map_smul' a x := by rw [smul_mul_assoc,map_smul];rfl }
  refine ⟨t,fun x hx => hf _ ((hz x).mpr hx),fun x hx => (hz x).mp (hd _ ?_)⟩
  intro y
  rw [mul_right_comm]
  exact hx y

/-- Annihilation by all positive homogeneous elements. -/
def Socle (I : Ideal R) (H : ℤ → R → Prop) (x : R) : Prop :=
  ∀ {p : ℤ} {y : R}, 0 < p → H p y → x*y ∈ I

variable (G : Grading (algebraMap K R) H)
include G

theorem socle_zero (hc : Connected K H) {f : R →ₗ[K] K}
    (hf : ∀ x ∈ L, f x = 0) (hd : ∀ x, (∀ y, f (x*y) = 0) → x ∈ L)
    (hx : Socle L H x) (hz : f x = 0) : x ∈ L := by
  apply hd
  intro y
  obtain ⟨S,hS⟩ := G.decompose y
  rw [← hS,Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [G.positive hj (G.homogeneous j _),mul_zero,map_zero]
  · obtain ⟨c,he⟩ := hc _ (G.homogeneous 0 y)
    rw [← he,mul_comm,← Algebra.smul_def,map_smul,hz,smul_zero]
  exact hf _ (hx hj (G.homogeneous j _))

variable [Fintype ι]

theorem top_exists [Nontrivial R] (he : 0 < d) (hr : ∀ i, H d (r i))
    [Module.Finite K (R ⧸ generated r Finset.univ)] :
    ∃ (N : ℕ) (t : R), H N t ∧ t ∉ generated r Finset.univ ∧
      VanishAbove (generated r Finset.univ) H N := by
  classical
  have h := G.quotient_bound hr
  have hN : VanishAbove (generated r Finset.univ) H (Nat.find h) := Nat.find_spec h
  generalize hn : Nat.find h = N at hN
  cases N with
  | zero =>
    have h1 : H 0 1 := by simpa only [map_one] using G.scalar 1
    refine ⟨0,1,h1,fun hmem => ?_,hN⟩
    obtain ⟨u,hu⟩ := generated_sum hmem
    have hh := congrArg (G.proj 0) hu
    rw [G.fixed h1,map_sum,Finset.sum_eq_zero] at hh
    · exact one_ne_zero hh
    intro i _
    rw [G.times (hr i),G.positive (by omega) (G.homogeneous _ _),mul_zero]
  | succ N =>
    have hc := Nat.find_min h (show N < Nat.find h by omega)
    unfold VanishAbove at hc
    push Not at hc
    obtain ⟨q,x,hq,hx,hnx⟩ := hc
    have hle : q ≤ ((N+1 : ℕ) : ℤ) := le_of_not_gt (fun hq' => hnx (hN hq' hx))
    exact ⟨N+1,x,by rwa [show ((N+1 : ℕ) : ℤ) = q by omega],hnx,hN⟩

theorem socle_detect (hc : Connected K H) (hr : ∀ i, H d (r i))
    {f : R →ₗ[K] K} (hf : ∀ x ∈ generated r Finset.univ, f x = 0)
    (hd : ∀ x, (∀ y, f (x*y) = 0) → x ∈ generated r Finset.univ)
    {N : ℕ} {t : R} (ht : H N t) (hnt : t ∉ generated r Finset.univ)
    (hu : VanishAbove (generated r Finset.univ) H N)
    (hx : Socle (generated r Finset.univ) H x) (hz : f (G.proj N x) = 0) :
    x ∈ generated r Finset.univ := by
  have hs : Socle (generated r Finset.univ) H t :=
    fun {p y} hp hy => hu (by omega) (G.multiply ht hy)
  have hn : f t ≠ 0 := fun h => hnt (socle_zero G hc hf hd hs h)
  have hm : f t • x - f x • t ∈ generated r Finset.univ := by
    apply socle_zero G hc hf hd
    · intro p y hp hy
      rw [sub_mul,smul_mul_assoc,smul_mul_assoc,Algebra.smul_def,Algebra.smul_def]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hx hp hy)) (Ideal.mul_mem_left _ _ (hs hp hy))
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have he := hf _ (G.projection_mem hr hm N)
  rw [map_sub,G.smul,G.smul,G.fixed ht,map_sub,map_smul,map_smul,hz,smul_zero,
    zero_sub,neg_eq_zero,smul_eq_mul] at he
  exact socle_zero G hc hf hd hx ((mul_eq_zero.mp he).resolve_right hn)

theorem Perfect.homogeneous [Nontrivial R]
    [Module.Finite K (R ⧸ generated r Finset.univ)] (hc : Connected K H) (he : 0 < d)
    (hr : ∀ i, H d (r i)) (h : Perfect K (generated r Finset.univ)) :
    ∃ N, PairingAt K r H N := by
  obtain ⟨f,hf,hd⟩ := h
  obtain ⟨N,t,ht,hnt,hu⟩ := top_exists G he hr
  let F : R →ₗ[K] K := {
    toFun z := f (G.proj N z)
    map_add' x y := by rw [map_add,map_add]
    map_smul' c x := by rw [G.smul,map_smul];rfl }
  refine ⟨N,F,fun _ hx => hf _ (G.projection_mem hr hx N),fun j x hj hx => ?_,?_⟩
  · change f (G.proj N x) = 0
    rw [G.on_pure hx,ite_eq_right (Ne.symm hj),map_zero]
  have aux (n : ℕ) (q : ℤ) (hq : N < q+n) (x : R) (hx : H q x)
      (hz : ∀ y, f (G.proj N (x*y)) = 0) : x ∈ generated r Finset.univ := by
    induction n generalizing q x with
    | zero => exact hu (by omega) hx
    | succ n ih =>
      apply socle_detect G hc hr hf hd ht hnt hu _ (by simpa only [mul_one] using hz 1)
      intro p y hp hy
      apply ih (q+p) (by omega) _ (G.multiply hx hy)
      intro z
      rw [mul_assoc,hz]
  intro x hx
  obtain ⟨S,hS⟩ := G.decompose x
  rw [← hS]
  apply Ideal.sum_mem
  intro q _
  by_cases hq : q < 0
  · rw [G.positive hq (G.homogeneous _ _)]
    exact Ideal.zero_mem _
  apply aux (N+1) q (by omega) _ (G.homogeneous q x)
  intro y
  have hm : f (G.proj N (x*G.proj (N-q) y)) = 0 := hx _
  rw [mul_comm,G.times (G.homogeneous _ _),sub_sub_cancel] at hm
  rw [G.times (G.homogeneous _ _),mul_comm]
  exact hm

end CharTwo.Vertex.Regular
