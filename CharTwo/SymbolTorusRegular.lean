import CharTwo.SymbolTorusCentral
import CharTwo.SymbolConjugatePatch
import CharTwo.SymbolBorelDensity
import CharTwo.LocalLieWeight

/-!
# Regular elements in a torus

The nonzero adjoint weights are finite, and each character cuts
out a proper closed subset of the torus. Simultaneously avoiding
the value one gives elements whose adjoint fixed space is the
torus fixed space. Their roots still have that property.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} (T : G.Torus r) {H : Subgroup (G.Point K)} {v : G.lie} {a : Lattice r}
  {t : TorusPoints K r} {M : ℕ}

def RegularAd (t : TorusPoints K r) : Prop :=
  ∀ a v, T.Weight a v → v ≠ 0 → a ≠ 0 → (character a t : K) ≠ 1

theorem RegularAd.of_pow (h : T.RegularAd (t^M)) : T.RegularAd t := by
  intro a v hw hn ha he
  apply h a v hw hn ha
  have hs (n : ℕ) : (character a (t^n) : K) = 1 := by
    induction n with
    | zero => rw [pow_zero,character_one,Units.val_one]
    | succ n ih => rw [pow_succ,character_mul,Units.val_mul,he,mul_one,ih]
  exact hs M

theorem root_exists [IsAlgClosed K] (t : TorusPoints K r) (hm : 0 < M) :
    ∃ u : TorusPoints K r, u^M = t := by
  choose f hf using fun i => IsAlgClosed.exists_pow_nat_eq (t i : K) hm
  have hn (i) : f i ≠ 0 := by
    intro h
    exact (t i).ne_zero ((hf i).symm.trans (by rw [h,zero_pow hm.ne']))
  refine ⟨fun i => Units.mk0 (f i) (hn i),?_⟩
  funext i
  apply Units.ext
  rw [Pi.pow_apply,Units.val_pow_eq_pow_val]
  exact hf i

theorem pow_surjective [IsAlgClosed K] (hm : 0 < M) {x : G.Point K} (hx : x ∈ T.τ.range) :
    ∃ y ∈ T.τ.range, y^M = x := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,hu⟩ := root_exists t hm
  exact ⟨T.τ u,⟨u,rfl⟩,by rw [← map_pow,hu]⟩

variable [CharP K 2] [Algebra.FiniteType K A] [Infinite K]

theorem ad_split : T.testWeights.Split G.localAction := by
  classical
  intro x
  obtain ⟨S,v,hv,he⟩ := T.ad_expansion x
  refine ⟨S,fun i => if i ∈ S then v i else 0,fun i => ?_,fun i hi => ite_eq_right hi,?_⟩
  · dsimp only
    split
    · next hi => exact T.test_eig_iff.mpr (hv i hi).1
    · exact Submodule.zero_mem _
  exact (Finset.sum_congr rfl (fun i hi => ite_eq_left hi)).trans he

open Classical in
def adSupport : Finset (Lattice r) :=
  Finset.univ.biUnion (fun i => T.ad_split.support (G.lieBasis i))

theorem weight_mem (hw : T.Weight a v) (hn : v ≠ 0) : a ∈ T.adSupport := by
  classical
  by_contra ha
  apply hn
  have he : T.ad_split.proj a v = v := T.ad_split.proj_same (T.test_eig_iff.mpr hw)
  rw [← he,← G.lieBasis.sum_repr v,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hz : T.ad_split.proj a (G.lieBasis i) = 0 :=
    T.ad_split.zero_outside (fun hh => ha (Finset.mem_biUnion.mpr ⟨i,hi,hh⟩))
  rw [map_smul,hz,smul_zero]

theorem regular_test : ∃ b : A, (∃ t, (T.τ t).eval b ≠ 0) ∧
    ∀ t, (T.τ t).eval b ≠ 0 → T.RegularAd t := by
  classical
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (T.τ.range : Set (G.Point K))
  let _ : I.IsPrime := T.connected_points.prime
  choose c hc using T.character_regular
  let S := T.adSupport.erase 0
  let b := ∏ i ∈ S, (c i - 1)
  refine ⟨b,?_,?_⟩
  · by_contra! h
    have hb : b ∈ I := by
      rintro _ ⟨u,rfl⟩
      exact h u
    obtain ⟨i,hi,he⟩ := Ideal.IsPrime.prod_mem_iff.mp hb
    obtain ⟨u,hu⟩ := Lattice.separate (K := K) (Finset.mem_erase.mp hi).1
    have hz := he (T.τ u) ⟨u,rfl⟩
    rw [map_sub,map_one,hc,sub_eq_zero] at hz
    exact hu (Units.ext (by rw [hz,character_zero,Units.val_one]))
  intro t ht a v hw hn ha he
  apply ht
  rw [show b = _ from rfl,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha,T.weight_mem hw hn⟩)
    (by rw [map_sub,map_one,hc,he,sub_self])

theorem RegularAd.fixed (h : T.RegularAd t) (hv : localAd (T.τ t) v = v) : T.Weight 0 v := by
  intro u
  rw [character_zero,Units.val_one,one_smul,← T.ad_split.sum_proj v,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hw : T.Weight a (T.ad_split.proj a v) := T.test_eig_iff.mp (T.ad_split.weight_proj _ _)
  by_cases hn : T.ad_split.proj a v = 0
  · rw [hn,map_zero]
  have ha : a = 0 := by
    by_contra ha
    apply h a _ hw hn ha
    have he := T.ad_split.torus_proj (t := T.τ t) ⟨t,rfl⟩ a v
    change T.ad_split.proj a (localAd (T.τ t) v) = T.χ a (T.τ t) • _ at he
    rw [hv,T.χ_apply] at he
    exact smul_left_injective K hn (he.symm.trans (one_smul K _).symm)
  rw [hw,ha,character_zero,Units.val_one,one_smul]

end
end CharTwo.AffineGroup.Torus
