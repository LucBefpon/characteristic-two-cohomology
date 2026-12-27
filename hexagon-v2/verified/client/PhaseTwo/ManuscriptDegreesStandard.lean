import Extension2C.PoincareAlgebra
import CharTwo.LocalImageDimension

/-! # High-degree relations detect homogeneous finite maps -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

namespace Generic
open CharTwo.Vertex CharTwo.Vertex.Regular CharTwo.Vertex.Free CharTwo.Vertex.Normalize
open CharTwo.Extension2C.PoincareAlgebra MvPolynomial

variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {H : ℤ → S → Prop} (L : Grading (algebraMap K S) H)
    {ι σ : Type} [Fintype ι] [Fintype σ] {v : ι → S} {ℓ : σ → S}

omit [Fintype ι] in
include L in
theorem next_piece (hv : ∀ i, H 1 (v i)) (h : Function.Surjective (aeval (R := K) v))
    (q : ℕ) : L.part (q+1 : ℕ) ≤ ⨆ i, (L.part q).map (LinearMap.mul K S (v i)) := by
  intro x hx
  obtain ⟨f,rfl⟩ := h x
  rw [←L.fixed hx]
  clear hx
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,L.on_pure (L.scalar _),ite_eq_right (by omega)]
    exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add,map_add];exact Submodule.add_mem _ hf hg
  | mul_X f i _ =>
    rw [map_mul,aeval_X,mul_comm,L.times (hv i),Nat.cast_succ,add_sub_cancel_right]
    exact (le_iSup (fun j => (L.part q).map (LinearMap.mul K S (v j))) i)
      (Submodule.mem_map.mpr ⟨_,L.homogeneous _ _,rfl⟩)

theorem piece_finite (h : StandardGraded K L) (q : ℕ) : Module.Finite K (L.part q) := by
  induction q with
  | zero =>
    rw [Nat.cast_zero]
    apply Submodule.finiteDimensional_of_le (S₂ := K ∙ (1 : S))
    intro x hx
    obtain ⟨c,rfl⟩ := h.connected _ hx
    exact Submodule.mem_span_singleton.mpr ⟨c,(Algebra.algebraMap_eq_smul_one c).symm⟩
  | succ q ih =>
    obtain ⟨J,hJ,v,hv,hg⟩ := h.gen_deg_one
    exact Submodule.finiteDimensional_of_le (next_piece L hv hg q)

theorem linear_system (h : StandardGraded K L) (n : ℕ)
    (hgen : ∀ x ∈ L.part (n+1 : ℕ), ∃ y : σ → S, (∀ i, y i ∈ L.part n) ∧ x = ∑ i, ℓ i * y i) :
    (aeval (R := K) ℓ).toRingHom.Finite := by
  let M := ⨆ i : Fin (n+1), L.part i.val
  have hM : Module.Finite K M := by
    let hfi (i : Fin (n+1)) := piece_finite L h i.val
    unfold M
    infer_instance
  let f := aeval (R := K) ℓ
  let := f.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K) S := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let P := MvPolynomial σ K
  let U := Submodule.span P (M : Set S)
  have hsmall (q : ℕ) (hq : q ≤ n) {x : S} (hx : x ∈ L.part q) : x ∈ U := by
    apply Submodule.subset_span
    exact (le_iSup (fun i : Fin (n+1) => L.part (i.val : ℤ)) ⟨q,by omega⟩) hx
  have step {b : S} (hb : b ∈ L.part 1) (x : S) (hx : x ∈ M) : b*x ∈ U := by
    have : M ≤ (U.restrictScalars K).comap (LinearMap.mul K S b) := by
      apply iSup_le
      intro i y hy
      change b*y ∈ U
      have hm := L.multiply hb hy
      rw [add_comm,← Nat.cast_succ] at hm
      by_cases hi : i.val = n
      · rw [hi] at hm
        obtain ⟨z,hz,he⟩ := hgen _ hm
        rw [he]
        apply Submodule.sum_mem
        intro j _
        have ht := U.smul_mem (X j : MvPolynomial σ K) (hsmall n le_rfl (hz j))
        change f (X j) * z j ∈ U at ht
        rwa [show f (X j) = ℓ j from aeval_X _ _] at ht
      exact hsmall (i.val+1) (by omega) hm
    exact this hx
  have hmul {b : S} (hb : b ∈ L.part 1) (x : S) (hx : x ∈ U) : b*x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem y hy => exact step hb _ hy
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [mul_add];exact Submodule.add_mem _ h₁ h₂
    | smul c y _ ih =>
      change b * (f c * y) ∈ U
      rw [mul_left_comm]
      exact U.smul_mem c ih
  obtain ⟨J,hJ,v,hv,hg⟩ := h.gen_deg_one
  have htop : U = ⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    clear hx
    obtain ⟨p,rfl⟩ := hg x
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C];exact hsmall 0 (Nat.zero_le _) (L.scalar c)
    | add _ _ h₁ h₂ => rw [map_add];exact Submodule.add_mem _ h₁ h₂
    | mul_X p i ih => rw [map_mul,aeval_X,mul_comm];exact hmul (hv i) _ ih
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp hM
  rw [RingHom.Finite,Module.finite_def]
  refine ⟨s,eq_top_iff.mpr ?_⟩
  rw [← htop]
  apply Submodule.span_le.mpr
  have hle : M ≤ (Submodule.span P (s : Set S)).restrictScalars K := by
    rw [←hs]
    exact Submodule.span_le.mpr (fun _ h => Submodule.subset_span h)
  exact fun _ h => hle h


end Generic

end
end PhaseTwo.ManuscriptDegrees
