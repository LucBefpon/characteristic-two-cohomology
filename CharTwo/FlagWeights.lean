import CharTwo.SymbolTorusProjection
import CharTwo.PerpProjection

/-!
# The weights of a complete flag represented by a multilinear form

At a nonvanishing tuple of eigenvectors, replacement of one entry by
an eigenvector can keep the value nonzero only at the same weight.
Consequently every eigenbasis modulo a step of the flag has the same
total weight as the corresponding block of the tuple.
-/
namespace CharTwo.Projective.FlagForm
open Function CharTwo.Lattice CharTwo.AffineGroup CharTwo.Symbol
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n r : ℕ}
    {T : G.Torus r} {π : Action K (G.Point K) V}
    {y : FlagForm K V n} {u v : Slots n → V} {b : Slots n → Lattice r}
    {a j : Lattice r}

variable (hw : y ∈ T.testWeights.eig (Form.act (Slots n) π) j)
    (hu : ∀ i, u i ∈ T.testWeights.eig π (b i)) (hn : y u ≠ 0)
include hw hu hn

theorem total_label : ∑ i, b i = -j := by
  by_contra he
  obtain ⟨t,ht⟩ := separate (K := K) he
  have hs := DFunLike.congr_fun (T.test_eig_iff.mp hw t⁻¹) u
  rw [Form.act_apply,map_inv T.τ,inv_inv,character_inv,← character_neg] at hs
  have he' : ⇑(π (T.τ t)) ∘ u = fun i => (Lattice.character (b i) t : K) • u i :=
    funext fun i => T.test_eig_iff.mp (hu i) t
  rw [he',MultilinearMap.map_smul_univ] at hs
  apply ht
  apply Units.ext
  rw [char_sum,Units.coe_prod]
  exact mul_right_cancel₀ hn hs

theorem replace_label (i : Slots n) {x : V} (hx : x ∈ T.testWeights.eig π a)
    (hz : y (update u i x) ≠ 0) : a = b i := by
  have he (l) : update u i x l ∈ T.testWeights.eig π (update b i a l) := by
    by_cases hl : l = i
    · subst l
      rw [update_self,update_self]
      exact hx
    rw [update_of_ne hl,update_of_ne hl]
    exact hu _
  have ht := (total_label hw he hz).trans (total_label hw hu hn).symm
  conv_rhs at ht => rw [← update_eq_self i b]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),Finset.sum_update_of_mem (Finset.mem_univ i)] at ht
  exact add_right_cancel ht

omit hw hu hn [Infinite K] in
theorem permutation {m : ℕ} (f : V →ₗ[K] Fin m → K) (z : Fin m → V)
    (hi : ∀ c : Fin m → K, (∑ i, c i • z i) ∈ f.ker → c = 0) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, f (z i) (σ i) ≠ 0 := by
  let M : Matrix (Fin m) (Fin m) K := Matrix.of (fun i k => f (z k) i)
  have hd : M.det ≠ 0 := by
    intro h
    obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hc
    apply hi
    apply LinearMap.mem_ker.mpr
    rw [map_sum]
    funext i
    have h' := congrFun he i
    rw [Matrix.mulVec,dotProduct] at h'
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) h'
    rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  rw [Matrix.det_apply] at hd
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ,fun i => ?_⟩
  have hp : ∏ k, M (σ k) k ≠ 0 := fun h => hσ (by rw [h,smul_zero])
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)

theorem block_sum (hy : y.Coherent) (k : Fin n)
    {z : Fin (k.val+1) → V} {c : Fin (k.val+1) → Lattice r}
    (hz : ∀ i, z i ∈ T.testWeights.eig π (c i))
    (hi : ∀ t : Fin (k.val+1) → K, (∑ i, t i • z i) ∈ y.flag (k.val+1) → t = 0) :
    ∑ i, c i = ∑ i, b ⟨k,i⟩ := by
  obtain ⟨σ,hσ⟩ := permutation (block y u k) z (by rw [hy.ker k hn];exact hi)
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp σ (fun l => b ⟨k,l⟩))
  exact replace_label hw hu hn ⟨k,σ i⟩ (hz i) (hσ i)

omit hw hu [Infinite K] in
theorem independent (hy : y.Coherent) (k : Fin n) (c : Fin (k.val+1) → K)
    (hc : (∑ i, c i • u ⟨k,i⟩) ∈ y.flag (k.val+1)) : c = 0 := by
  rw [← hy.ker k hn,LinearMap.mem_ker] at hc
  change block y u k (combine u k c) = 0 at hc
  rw [hy.alt.combine] at hc
  exact (smul_eq_zero.mp hc).resolve_left hn

theorem compare_blocks (hy : y.Coherent) {c : Slots n → Lattice r}
    (hv : ∀ i, v i ∈ T.testWeights.eig π (c i)) (hn' : y v ≠ 0) (k : Fin n) :
    ∑ i, c ⟨k,i⟩ = ∑ i, b ⟨k,i⟩ :=
  block_sum hw hu hn hy k (z := fun i => v ⟨k,i⟩) (fun i => hv ⟨k,i⟩) (independent hn' hy k)

omit hw hu hn [Infinite K] in
theorem step [Module.Finite K V] (hy : y.Coherent) (h : y ≠ 0)
    (hd : Module.finrank K V = n) {x : V} (hx : x ≠ 0) :
    ∃ k : Fin n, x ∈ y.flag k.val ∧ x ∉ y.flag (k.val+1) := by
  classical
  have hl : y.flag n = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.add_right_cancel
      ((hy.rank h hd n le_rfl).trans (zero_add n).symm))
  have hu' : x ∉ y.flag n := by rwa [hl,Submodule.mem_bot]
  have hm : ∃ m, x ∉ y.flag m := ⟨_,hu'⟩
  have hh := Nat.find_spec hm
  have hw' := Nat.find_min' hm hu'
  cases he : Nat.find hm with
  | zero =>
    rw [he,first] at hh
    exact (hh (Submodule.mem_top)).elim
  | succ k =>
    rw [he] at hh hw'
    exact ⟨⟨k,hw'⟩,not_not.mp (Nat.find_min hm (show k < _ by omega)),hh⟩

variable {S : Submodule ℤ (Lattice r)}
    (hs : ∀ k : Fin n, (∑ i, b ⟨k,i⟩) ∈ S)
include hs

omit hw in
theorem preceding (hy : y.Coherent) (m : ℕ) (hm : m ≤ n) :
    ∃ (z : Fin m → V) (c : Fin m → Lattice r), (∀ i, z i ∈ T.testWeights.eig π (c i)) ∧
      (∑ i, c i) ∈ S ∧ ∀ t : Fin m → K, (∑ i, t i • z i) ∈ y.flag m → t = 0 := by
  cases m with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),by simp,fun _ _ => funext (fun i => Fin.elim0 i)⟩
  | succ m =>
    let k : Fin n := ⟨m,hm⟩
    exact ⟨fun i => u ⟨k,i⟩,fun i => b ⟨k,i⟩,fun i => hu ⟨k,i⟩,hs k,independent hn hy k⟩

theorem labels_mem [Module.Finite K V] (hy : y.Coherent) (hd : Module.finrank K V = n)
    {x : V} (hx : x ≠ 0) (he : x ∈ T.testWeights.eig π a) : a ∈ S := by
  obtain ⟨k,hk,hl⟩ := step hy (fun h => hn (by rw [h];rfl)) hd hx
  obtain ⟨z,c,hz,hc,hi⟩ := preceding hu hn hs hy k.val k.isLt.le
  let Z : Fin (k.val+1) → V := Fin.cons x z
  let C : Fin (k.val+1) → Lattice r := Fin.cons a c
  have hZ : ∀ i, Z i ∈ T.testWeights.eig π (C i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact he
    | succ i => simpa only [Z,C,Fin.cons_succ] using hz i
  have ht : ∀ t : Fin (k.val+1) → K, (∑ i, t i • Z i) ∈ y.flag (k.val+1) → t = 0 := by
    intro t h
    simp only [Fin.sum_univ_succ,Z,Fin.cons_zero,Fin.cons_succ] at h
    have he' := hi (fun i => t i.succ)
      (((y.flag k.val).add_mem_iff_right ((y.flag k.val).smul_mem (t 0) hk)).mp
        (y.descending (Nat.le_succ _) h))
    have h0 : t 0 = 0 := by
      have ht' (i : Fin k.val) : t i.succ = 0 := congrFun he' i
      simp only [ht',zero_smul,Finset.sum_const_zero,add_zero] at h
      by_contra h0
      apply hl
      simpa only [inv_smul_smul₀ h0] using (y.flag (k.val+1)).smul_mem (t 0)⁻¹ h
    funext i
    exact Fin.cases h0 (fun i => congrFun he' i) i
  have hh := block_sum hw hu hn hy k hZ ht
  rw [Fin.sum_univ_succ] at hh
  simp only [C,Fin.cons_zero,Fin.cons_succ] at hh
  exact (S.add_mem_iff_left hc).mp (hh.symm ▸ hs k)

omit hw hu hn hs in
theorem eigen_tuple (s : T.testWeights.Split π) (h : y ≠ 0) :
    ∃ (u : Slots n → V) (b : Slots n → Lattice r),
      (∀ i, u i ∈ T.testWeights.eig π (b i)) ∧ y u ≠ 0 := by
  classical
  obtain ⟨z,hz⟩ := exists_tuple h
  have hh := y.map_sum_finset (fun i m => s.proj m (z i)) (fun i => s.support (z i))
  simp only [s.sum_proj] at hh
  rw [hh] at hz
  obtain ⟨c,_,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact ⟨_,c,fun i => s.weight_proj (c i) (z i),hc⟩

end
end CharTwo.Projective.FlagForm
