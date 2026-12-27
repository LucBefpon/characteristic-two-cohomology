import CharTwo.FlagGeneration
import CharTwo.FlagLimit

/-!
# Changing all slots of a flag after specialization

A nonzero value at a tuple obtained by applying an equivariant path
to eigenvectors gives another nonzero value at a tuple of eigenvectors.
Each slot moves by an integral multiple of the path weight. This works
for nonprimitive weights as well.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice CharTwo.Lattice.Diagonal Symbol Point CharTwo.Projective Polynomial Function
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n r : ℕ}
    {T : G.Torus r} {π : Action K (G.Point K) V}
    {b : Module.Basis (Fin n) K V} {a i : Lattice r} {P : G.Point K[X]} {w : Module.End ℤ (Lattice r)}
    {x y : FlagForm K V n} {u : Slots n → V} {c : Slots n → Lattice r} {g : G.Point K}

theorem Realizes.eig (h : T.Realizes g w) {v : V} (he : v ∈ T.testWeights.eig π a) :
    π g v ∈ T.testWeights.eig π (w a) := by
  apply T.test_eig_iff.mpr
  intro t
  obtain ⟨z,hz,hw⟩ := h t
  have ht : T.τ t * g = g * T.τ z := by rw [← hz,← mul_assoc,mul_inv_cancel_left]
  rw [← mul_apply_eq_comp,← map_mul,ht,map_mul,mul_apply_eq_comp,
    T.test_eig_iff.mp he,map_smul,hw]

theorem Realizes.label (h : T.Realizes g w) {v y : V} (he : v ∈ T.testWeights.eig π a)
    (hy : y ∈ T.testWeights.eig π i) (hn : y ≠ 0) {l : K} (hl : y = l • π g v) :
    w a = i := by
  by_contra hne
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  have hw : y ∈ T.testWeights.eig π (w a) := hl.symm ▸ (T.testWeights.eig π _).smul_mem l (h.eig he)
  exact ht (Units.ext (smul_left_injective K hn
    ((T.test_eig_iff.mp hw t).symm.trans (T.test_eig_iff.mp hy t))))

omit [Infinite K] in
theorem change_tuple {I : Type} [Fintype I] (f : Form K V I) (z : I → V)
    (h : f z ≠ 0) (Q : I → V → Prop)
    (hQ : ∀ i (l : V →ₗ[K] K), l (z i) ≠ 0 → ∃ y, Q i y ∧ l y ≠ 0) :
    ∃ v : I → V, (∀ i, Q i (v i)) ∧ f v ≠ 0 := by
  classical
  suffices hh : ∀ E : Finset I, ∃ v : I → V, f v ≠ 0 ∧
      (∀ i ∈ E, Q i (v i)) ∧ (∀ i ∉ E, v i = z i) by
    obtain ⟨v,hv,he,_⟩ := hh Finset.univ
    exact ⟨v,fun i => he i (Finset.mem_univ _),hv⟩
  intro E
  induction E using Finset.induction_on with
  | empty => exact ⟨z,h,fun _ h => (Finset.notMem_empty _ h).elim,fun _ _ => rfl⟩
  | insert i E hi ih =>
    obtain ⟨v,hv,hE,he⟩ := ih
    have hn : f.toLinearMap v i (z i) ≠ 0 := by
      change f (update v i (z i)) ≠ 0
      rwa [← he i hi,update_eq_self]
    obtain ⟨t,ht,hz⟩ := hQ i _ hn
    refine ⟨update v i t,hz,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk'
      · rwa [update_self]
      rw [update_of_ne (ne_of_mem_of_not_mem hk' hi)]
      exact hE k hk'
    intro k hk
    rw [Finset.mem_insert,not_or] at hk
    rw [update_of_ne hk.1,he k hk.2]

variable (s : T.testWeights.Split π) (reg : Flag.RegularCoefficients π)
    (hp : T.Scaled a P) (ha : a ≠ 0)
include s reg hp ha

theorem Scaled.transformed (hu : ∀ j, u j ∈ T.testWeights.eig π (c j)) {t : K}
    (hx : x (π (specializeAt t P) ∘ u) ≠ 0) :
    ∃ (v : Slots n → V) (d : Slots n → Lattice r), x v ≠ 0 ∧
      (∀ j, v j ∈ T.testWeights.eig π (d j)) ∧ ∀ j, ∃ m : ℕ, d j = ray (c j) a m := by
  let Q (j : Slots n) (v : V) := ∃ m : ℕ, v ∈ T.testWeights.eig π (ray (c j) a m)
  have hQ (j) (l : V →ₗ[K] K) (hl : l ((π (specializeAt t P) ∘ u) j) ≠ 0) :
      ∃ v, Q j v ∧ l v ≠ 0 := by
    obtain ⟨m,hm⟩ := Scaled.coeff_some s reg hp ha (hu j) l hl
    exact ⟨_,⟨m,s.weight_proj _ _⟩,hm⟩
  obtain ⟨v,hv,hn⟩ := change_tuple _ _ hx Q hQ
  choose m hm using hv
  exact ⟨v,_,hn,hm,fun j => ⟨m j,rfl⟩⟩

variable (q : T.testWeights.Split (Form.act (Slots n) π))
    (he : x ∈ T.testWeights.eig (Form.act (Slots n) π) i)
include he

omit s reg in
theorem Scaled.some_tuple (hr : Flag.RegularCoefficients (Form.act (Slots n) π)) {m : ℕ}
    (hn : Scaled.component q i a P x m u ≠ 0) :
    ∃ t : K, x (π (specializeAt t P⁻¹) ∘ u) ≠ 0 := by
  obtain ⟨t,ht⟩ := Scaled.eval_some q hr hp ha he (Form.atTuple u) (m := m) hn
  exact ⟨t,by rw [map_inv];exact ht⟩

theorem Scaled.block_displacement [Module.Finite K V] (hc : x.Coherent)
    (hu : ∀ j, u j ∈ T.testWeights.eig π (c j)) (hn : x u ≠ 0)
    (hw : T.Realizes g w) {m : ℕ} {l : K}
    (hl : Scaled.component q i a P x m = l • Form.act (Slots n) π g x)
    (hy : Scaled.component q i a P x m ≠ 0) (k : Fin n) :
    (∑ j, c ⟨k,j⟩) - w (∑ j, c ⟨k,j⟩) ∈ (ℤ ∙ a) := by
  have hln : l ≠ 0 := fun hz => hy (by rw [hl,hz,zero_smul])
  let z := π g ∘ u
  have hz : Scaled.component q i a P x m z ≠ 0 := by
    have hu' : π g⁻¹ ∘ z = u := by
      funext j
      dsimp only [z,Function.comp_apply]
      rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    rw [hl,smul_apply,Form.act_apply,hu',smul_eq_mul]
    exact mul_ne_zero hln hn
  obtain ⟨t,ht⟩ := Scaled.some_tuple hp ha q he (Form.regular reg _) hz
  obtain ⟨v,d,hv,hd,hs⟩ := Scaled.transformed s reg hp.inverse ha
    (u := z) (c := w ∘ c) (fun j => hw.eig (hu j)) ht
  have h1 := FlagForm.compare_blocks he hu hn hc hd hv k
  nth_rw 1 [← h1]
  rw [map_sum,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨o,ho⟩ := hs ⟨k,j⟩
  rw [ho,Function.comp_apply,ray,add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem Scaled.displacement [Module.Finite K V] (M : MatrixModel π b)
    (hc : x.Coherent) (hx : x ≠ 0) (hw : T.Realizes g w) {m : ℕ} {l : K}
    (hl : Scaled.component q i a P x m = l • Form.act (Slots n) π g x)
    (hy : Scaled.component q i a P x m ≠ 0) (j : Lattice r) : j - w j ∈ (ℤ ∙ a) := by
  let S := (ℤ ∙ a).comap (LinearMap.id - w)
  obtain ⟨u,c,hu,hn⟩ := FlagForm.eigen_tuple s hx
  have hs : ∀ k : Fin n, (∑ j, c ⟨k,j⟩) ∈ S :=
    fun k => Scaled.block_displacement s reg hp ha q he hc hu hn hw hl hy k
  have hd : Module.finrank K V = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  exact M.generates (S := S) (T := T) (fun _ _ h0 h1 =>
    FlagForm.labels_mem he hu hn hs hc hd h0 h1) j

end
end CharTwo.AffineGroup.Torus
