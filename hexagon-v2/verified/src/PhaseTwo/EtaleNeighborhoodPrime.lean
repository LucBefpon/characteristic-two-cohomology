import PhaseTwo.EtaleNeighborhoodPure
import PhaseTwo.SplitOpenImage

/-! # A jet lifting point sees a dense open in every throughgoing prime -/

namespace PhaseTwo.EtaleNeighborhood
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000


open PhaseTwo.Multiplicity
variable {K R S T : Type} [Field K] [CommRing R] [CommRing S] [CommRing T]
    [Algebra K R] [Algebra K S] [Algebra K T] {f : R →ₐ[K] S} {u : S →ₐ[K] K}


theorem prime_contract [Algebra.FiniteType K R] (h : JetAt f u) (p : Ideal R)
    [p.IsPrime] (hp : p ≤ RingHom.ker (u.comp f)) {a : R} (ha : f a ∈ p.map f) :
    a ∈ p := by
  let := Algebra.FiniteType.isNoetherianRing K R
  let x := Ideal.Quotient.liftₐ p (u.comp f) (fun _ hr => hp hr)
  let t := Ideal.Quotient.mkₐ K p
  have he : t a = 0 := by
    apply adic_separated (RingHom.ker x) (RingHom.ker_ne_top x)
    intro n
    obtain ⟨g,⟨_,hg⟩,_⟩ := h _ (residue x n) (residue_nil x n) ((jet x n).comp t) rfl
    have hj : p.map f ≤ RingHom.ker g := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change (g.comp f) r = 0
      rw [hg,AlgHom.comp_apply,show t r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero]
    have hz : (g.comp f) a = 0 := hj ha
    rw [hg,AlgHom.comp_apply,jet_eq_zero] at hz
    exact Ideal.pow_le_pow_right (Nat.le_succ _) hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

theorem prime_lifts [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (h : JetAt f u) (p : Ideal R) [p.IsPrime] (hp : p ≤ RingHom.ker (u.comp f)) :
    ∃ a : R, a ∉ p ∧ ∀ x : R →ₐ[K] K, p ≤ RingHom.ker x → x a ≠ 0 →
      ∃ y : S →ₐ[K] K, y.comp f = x := by
  let t := Ideal.Quotient.mkₐ K p
  let q := Ideal.Quotient.mkₐ K (p.map f)
  let l := Ideal.Quotient.liftₐ p (q.comp f) (fun _ hr =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f hr))
  have hi : Function.Injective l := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K p z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (prime_contract h p hp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  obtain ⟨b,hb,H⟩ := SplitOpen.image l hi
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K p b
  refine ⟨a,fun ha => hb (Ideal.Quotient.eq_zero_iff_mem.mpr ha),?_⟩
  intro x hx ha
  let v := Ideal.Quotient.liftₐ p x (fun _ hr => hx hr)
  obtain ⟨w,hw⟩ := H v ha
  exact ⟨w.comp q,AlgHom.ext fun r => DFunLike.congr_fun hw (t r)⟩


end
end PhaseTwo.EtaleNeighborhood
