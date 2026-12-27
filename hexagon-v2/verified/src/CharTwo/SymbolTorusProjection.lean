import CharTwo.SymbolTorusNormalizer
import CharTwo.SymbolJetWeights
import CharTwo.SymbolLineOrbit

/-!
# Weight decomposition before a choice of positive roots

Only the torus and its characters are needed for decomposition. In
particular, the action on a complete flag orbit and the conjugation
action on the coordinate algebra admit projections for every torus.
-/
namespace CharTwo
open CharTwo.Lattice Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace AffineGroup.Torus
variable {K A V : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)
  {π : Action K (G.Point K) V}

/-- Weight indices with the trivial height and no unipotent conditions. -/
def testWeights : Weights K (G.Point K) (Lattice r) where
  torus := T.τ.range
  upper := ∅
  lower := ∅
  χ := T.χ
  ht _ := 0
  separate := T.separate

theorem test_eig_iff {i : Lattice r} {x : V} :
    x ∈ T.testWeights.eig π i ↔ ∀ t, π (T.τ t) x = (character i t : K) • x := by
  constructor
  · intro h t
    exact (h _ ⟨t,rfl⟩).trans (congrArg (· • x) (T.χ_apply _ _))
  · rintro h _ ⟨t,rfl⟩
    exact (h t).trans (congrArg (· • x) (T.χ_apply _ _).symm)

theorem testSplit (W : G.Representation V) : T.testWeights.Split (Representation.onPoints W) := by
  intro x
  obtain ⟨S,v,he,hz,ht⟩ := T.eigen_expansion W x
  exact ⟨S,v,fun i => T.test_eig_iff.mpr (he i),hz,ht⟩

theorem diagonal_split : T.testWeights.Split G.diagonal := by
  have h := T.testSplit G.conjugation.rep
  have he : Representation.onPoints G.conjugation.rep = G.diagonal := by
    ext g a
    rw [AlgebraAction.act_rep,G.conjugation_act]
    rfl
  rwa [he] at h

theorem split_regular [Module.Finite K V] (reg : Flag.RegularCoefficients π) :
    T.testWeights.Split π := by
  classical
  intro x
  let b := Module.finBasis K V
  choose a ha using fun i => reg (b.coord i) x
  obtain ⟨S,v,hv⟩ := T.expand (∑ i, b i ⊗ₜ[K] a i)
  have he (t : TorusPoints K r) : ∑ i ∈ S, (character i t : K) • v i = π (T.τ t) x := by
    rw [hv S (Finset.Subset.refl _)]
    simp only [map_sum, Bar.FiniteGroup.slice_simple, AlgHom.toLinearMap_apply, ha,
      Module.Basis.coord_apply,b.sum_repr]
  refine ⟨S, (fun i => if i ∈ S then v i else 0), ?_, fun i h => ite_eq_right h, ?_⟩
  · intro i
    apply T.test_eig_iff.mpr
    intro u
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      apply coefficient_eq (K := K) S (fun j => π (T.τ u) (v j))
        (fun j => (character j u : K) • v j) _ i hi
      intro t
      calc
        _ = π (T.τ u) (∑ j ∈ S, (character j t : K) • v j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
        _ = π (T.τ (u*t)) x := by rw [he,map_mul,map_mul,mul_apply_eq_comp]
        _ = _ := by
          rw [← he,mul_comm u]
          exact Finset.sum_congr rfl fun j _ => by rw [character_mul,Units.val_mul,mul_smul]
    · simp only [ite_eq_right hi,map_zero,smul_zero]
  · rw [← show π (T.τ 1) x = x by rw [map_one,map_one,one_apply_eq_self],← he]
    exact Finset.sum_congr rfl fun i hi => by simp only [ite_eq_left hi,character_one,Units.val_one,one_smul]

theorem line_eigen (s : T.testWeights.Split π) {x : V} (hx : x ≠ 0)
    (h : T.τ.range ≤ Projective.line π x) :
    ∃ i, ∀ t, π (T.τ t) x = (character i t : K) • x := by
  have hn : ∃ i, s.proj i x ≠ 0 := by
    by_contra! he
    apply hx
    rw [← s.sum_proj x]
    exact Finset.sum_eq_zero fun i _ => he i
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,fun t => ?_⟩
  obtain ⟨c,hc⟩ := h (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)
  have he := congrArg (s.proj i) hc
  rw [s.torus_proj ⟨t,rfl⟩,map_smul] at he
  have he' : (character i t : K) = c := (T.χ_apply i t).symm.trans (smul_left_injective K hi he)
  rw [hc,he']

variable (s : T.testWeights.Split π)

theorem extract_shift (i j : Lattice r) (f : V →ₗ[K] K) (x : V) :
    Lattice.extract K (j+i) (fun t => (character j t : K) * f (π (T.τ t) x)) =
      f (s.proj i x) := by
  have he (k : Lattice r) (t : TorusPoints K r) :
      π (T.τ t) (s.proj k x) = (character k t : K) • s.proj k x :=
    (s.weight_proj k x _ ⟨t,rfl⟩).trans (congrArg (· • s.proj k x) (T.χ_apply k t))
  have hf : (fun t => (character j t : K) * f (π (T.τ t) x)) =
      ∑ k ∈ s.support x, fun t => f (s.proj k x) * (character (j+k) t : K) := by
    funext t
    conv_lhs => rw [← s.sum_proj x,map_sum,map_sum,Finset.mul_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he,map_smul,smul_eq_mul,character_add,Units.val_mul]
    ring
  rw [hf,map_sum,Finset.sum_eq_single i]
  · rw [extract_mul,extract_character,ite_eq_left rfl,mul_one]
  · intro k _ hk
    rw [extract_mul,extract_character,ite_eq_right (fun h => hk (add_left_cancel h.symm)),mul_zero]
  · intro hi
    rw [show s.proj i x = 0 from s.zero_outside hi,map_zero,extract_mul,zero_mul]

theorem extract_value (i : Lattice r) (f : V →ₗ[K] K) (x : V) :
    Lattice.extract K i (fun t => f (π (T.τ t) x)) = f (s.proj i x) := by
  simpa only [zero_add,character_zero,Units.val_one,one_mul] using T.extract_shift s i 0 f x

end AffineGroup.Torus
end
end CharTwo
