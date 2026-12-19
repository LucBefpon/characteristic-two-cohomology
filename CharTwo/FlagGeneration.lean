import CharTwo.FlagWeights
import CharTwo.VertexTorusMatrix

/-!
# A generating matrix representation detects the entire character lattice

If all the weights of the representation belong to a given submodule,
the same holds for the supports of every regular function restricted
to the torus. Every character occurs by closedness of the torus.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice CharTwo.Lattice.Diagonal Symbol
noncomputable section
set_option autoImplicit false
variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {n r : ℕ}
    {T : G.Torus r} {π : Action K (G.Point K) V}
    {b : Module.Basis (Fin n) K V} {S : Submodule ℤ (Lattice r)}

def Supported (S : Submodule ℤ (Lattice r)) (f : TorusPoints K r → K) : Prop :=
  ∃ E : Finset (Lattice r), (∀ i ∈ E, i ∈ S) ∧ f ∈ band K E

omit [Infinite K] in
theorem Supported.polynomial {ι : Type} (f : ι → TorusPoints K r → K)
    (hf : ∀ i, Supported S (f i)) (p : MvPolynomial ι K) :
    Supported S (fun z => MvPolynomial.aeval (fun i => f i z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨{0},fun _ h => (Finset.mem_singleton.mp h).symm ▸ S.zero_mem,?_⟩
    simp only [MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]
    exact constant_mem _
  | add p q ih ik =>
    obtain ⟨E,hE,he⟩ := ih
    obtain ⟨D,hD,hd⟩ := ik
    refine ⟨E ∪ D,fun i hi => (Finset.mem_union.mp hi).elim (hE i) (hD i),?_⟩
    simp only [map_add]
    exact Submodule.add_mem _ (band_mono K Finset.subset_union_left he)
      (band_mono K Finset.subset_union_right hd)
  | mul_X p i ih =>
    obtain ⟨E,hE,he⟩ := ih
    obtain ⟨D,hD,hd⟩ := hf i
    refine ⟨Finset.image₂ (·+·) E D,?_,?_⟩
    · intro j hj
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_image₂.mp hj
      exact S.add_mem (hE _ hx) (hD _ hy)
    simp only [map_mul,MvPolynomial.aeval_X]
    exact band_mul he hd

theorem Supported.detect {a : Lattice r} (h : Supported S (mon K a)) : a ∈ S := by
  obtain ⟨E,hE,he⟩ := h
  obtain ⟨c,hc⟩ := band_expansion he
  by_contra ha
  have hd : mon K a = ∑ i ∈ E, fun x => c i * (character i x : K) := by
    funext x
    rw [Finset.sum_apply,hc]
  have hz := congrArg (Lattice.extract K a) hd
  unfold mon at hz
  rw [extract_character,ite_eq_left rfl,map_sum,Finset.sum_eq_zero] at hz
  · exact one_ne_zero hz
  intro i hi
  rw [extract_mul,extract_character,ite_eq_right (show a ≠ i from fun h => ha (h.symm ▸ hE i hi)),mul_zero]

theorem supported_coeff (s : T.testWeights.Split π)
    (hs : ∀ a, ∀ x : V, x ≠ 0 → x ∈ T.testWeights.eig π a → a ∈ S)
    (l : V →ₗ[K] K) (v : V) : Supported S (fun t => l (π (T.τ t) v)) := by
  classical
  let E := (s.support v).filter (· ∈ S)
  refine ⟨E,fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
  have hw (i : Lattice r) (t : TorusPoints K r) :=
    T.test_eig_iff.mp (s.weight_proj i v) t
  have he : (fun t => l (π (T.τ t) v)) = ∑ i ∈ E, l (s.proj i v) • mon K i := by
    funext t
    conv_lhs => rw [← s.sum_proj v,map_sum,map_sum]
    rw [Finset.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
      (Finset.sum_subset (Finset.filter_subset (· ∈ S) _) (fun i hi hh => ?_)).symm
    · rw [hw,map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
      rfl
    have hz : s.proj i v = 0 := by
      by_contra hn
      exact hh (Finset.mem_filter.mpr ⟨hi,hs i _ hn (s.weight_proj _ _)⟩)
    rw [hz,map_zero,zero_smul]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (mon_mem hi)

theorem MatrixModel.generates [Module.Finite K V] (M : MatrixModel π b)
    (hs : ∀ a, ∀ x : V, x ≠ 0 → x ∈ T.testWeights.eig π a → a ∈ S)
    (a : Lattice r) : a ∈ S := by
  obtain ⟨c,hc⟩ := T.character_regular a
  obtain ⟨p,rfl⟩ := M.onto c
  have he : mon K a = fun t => MvPolynomial.aeval (entries b (π (T.τ t))) p :=
    funext fun t => (hc t).symm.trans (M.eval_poly p _)
  apply Supported.detect (K := K)
  rw [he]
  exact Supported.polynomial (fun i t => entries b (π (T.τ t)) i)
    (fun i => supported_coeff (T.split_regular M.reg) hs (b.coord i.1) (b i.2)) p

end
end CharTwo.AffineGroup.Torus
