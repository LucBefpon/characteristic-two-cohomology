import PhaseTwo.ManuscriptEmbeddingDivisor

/-!
# Minimal components and nonzero principal ideals

A denominator chosen maximal among those contained in a prescribed prime
is already prime. This also supplies a separating multiplier for each
component of a radical ideal.
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable {P I : Ideal R}

def divide (I : Ideal R) (a : R) : Ideal R where
  carrier := {x | x*a ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x+y)*a ∈ I
    rw [add_mul]; exact I.add_mem hx hy
  smul_mem' := by
    intro x y hy
    change (x*y)*a ∈ I
    rw [mul_assoc]; exact I.mul_mem_left _ hy

theorem mem_divide {a b : R} : b ∈ divide I a ↔ b*a ∈ I := Iff.rfl

theorem more_divide (I : Ideal R) (a b : R) : divide I a ≤ divide I (b*a) := by
  intro x hx
  rw [mem_divide,mul_left_comm];exact I.mul_mem_left b hx

variable [IsNoetherianRing R]

theorem witness (h : P ∈ I.minimalPrimes) : ∃ a, P = divide I a := by
  obtain ⟨a,ha,hm⟩ := exists_maximalFor_of_wellFoundedGT
    (fun a => divide I a ≤ P) (divide I) ⟨1,fun x hx => h.1.2 (by simpa only [mem_divide,mul_one] using hx)⟩
  refine ⟨a,le_antisymm (h.2 ⟨?_,fun x hx => I.mul_mem_right a hx⟩ ha) ha⟩
  refine ⟨ne_top_of_le_ne_top h.1.1.ne_top ha,?_⟩
  intro x y hxy
  by_cases hy : y ∈ divide I a
  · exact .inr hy
  have hle : divide I (y*a) ≤ P := by
    intro b hb
    by_contra hn
    have hs : divide I (b*a) ≤ P := by
      intro c hc
      exact (h.1.1.mem_or_mem (ha (show c*b ∈ divide I a by
        rw [mem_divide,mul_assoc];exact hc))).resolve_right hn
    apply hy
    apply hm hs (more_divide I a b)
    rw [mem_divide,mul_left_comm]
    exact hb
  left
  apply hm hle (more_divide I a y)
  rw [mem_divide,←mul_assoc]
  exact hxy

theorem separate (h : P ∈ I.minimalPrimes) :
    ∃ a ∉ P, ∀ x ∈ P, x*a ∈ I.radical := by
  obtain ⟨a,ha⟩ := witness (I := I.radical) (P := P) (by rw [Ideal.radical_minimalPrimes];exact h)
  refine ⟨a,fun hm => ?_,fun x hx => mem_divide.mp (ha ▸ hx)⟩
  have hh : a*a ∈ I.radical := mem_divide.mp (ha ▸ hm)
  have hi := Ideal.mem_radical_of_pow_mem (m := 2) (I := I) (x := a) (by rw [sq];exact hh)
  apply h.1.1.ne_top
  rw [ha,Ideal.eq_top_iff_one,mem_divide,one_mul]
  exact hi

variable [IsDomain R] [IsIntegrallyClosed R]

theorem principal_divisor {a : R} (ha : a ≠ 0) (hp : P ∈ (Ideal.span {a}).minimalPrimes) :
    Divisor P := by
  have h₀ : a ∈ P := hp.1.2 (Ideal.subset_span rfl)
  refine ⟨hp.1.1,fun h => ha ((P.eq_bot_iff.mp h) _ h₀),?_⟩
  intro Q hq hn hle
  by_cases hm : a ∈ Q
  · exact hp.2 ⟨hq,(Ideal.span_singleton_le_iff_mem Q).mpr hm⟩ hle
  exfalso
  obtain ⟨b,hb⟩ := witness hp
  let L := FractionRing R
  let i := algebraMap R L
  let y := i b / i a
  let M := Submodule.map (Algebra.linearMap R L) Q
  have hne : i a ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp ha
  have hM : M ≠ ⊥ := by
    intro hz
    apply hn
    refine Q.eq_bot_iff.mpr fun c hc => ?_
    exact (IsFractionRing.to_map_eq_zero_iff (K := L)).mp (M.eq_bot_iff.mp hz _ ⟨c,hc,rfl⟩)
  have hfg : M.FG := Submodule.FG.map _ (Ideal.fg_of_isNoetherianRing Q)
  have h : IsIntegral R y := by
    refine isIntegral_of_smul_mem_submodule M hM hfg y ?_
    rintro _ ⟨c,hc,rfl⟩
    have hd : c*b ∈ Ideal.span {a} := mem_divide.mp (hb ▸ hle hc)
    obtain ⟨k,hk⟩ := Ideal.mem_span_singleton'.mp hd
    have hk' : k ∈ Q := (hq.mem_or_mem (show k*a ∈ Q by rw [hk];exact Q.mul_mem_right _ hc)).resolve_right hm
    refine ⟨k,hk',?_⟩
    change i k = i b / i a * i c
    rw [div_mul_eq_mul_div,eq_div_iff hne,←map_mul,←map_mul,hk,mul_comm]
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  apply hp.1.1.ne_top
  rw [hb,Ideal.eq_top_iff_one,mem_divide,one_mul,Ideal.mem_span_singleton']
  exact ⟨k,IsFractionRing.injective R L (by rw [map_mul,hk];exact div_mul_cancel₀ _ hne)⟩

end
end PhaseTwo.ManuscriptEmbedding
