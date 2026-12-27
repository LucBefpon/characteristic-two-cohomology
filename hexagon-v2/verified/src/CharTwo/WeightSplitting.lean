import CharTwo.Characters
import CharTwo.RootData
import CharTwo.PointActions
import CharTwo.SymbolHeight

/-! # Splitting every rational representation under the actual torus -/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [AddCommGroup M] [Module K M] {r : ℕ}

namespace Torus
variable (T : G.Torus r)

theorem expand (t : M ⊗[K] A) :
    ∃ (S : Finset (Lattice r)) (v : Lattice r → M),
      ∀ S' : Finset (Lattice r), S ⊆ S' → ∀ u : TorusPoints K r,
        ∑ i ∈ S', (character i u : K) • v i =
          Bar.FiniteGroup.slice (T.τ u).eval.toLinearMap t := by
  classical
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    obtain ⟨S, v, hv⟩ := hs
    obtain ⟨R, w, hw⟩ := ht
    refine ⟨S ∪ R, v+w, fun U h u => ?_⟩
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv U (Finset.subset_union_left.trans h),
      hw U (Finset.subset_union_right.trans h), map_add]
  | tmul x a =>
    obtain ⟨S, c, hc⟩ := T.regular a
    refine ⟨S, (fun i => if i ∈ S then c i • x else 0), fun U h u => ?_⟩
    rw [← Finset.sum_subset h (fun i _ hi => by simp [hi]), Bar.FiniteGroup.slice_simple,
      AlgHom.toLinearMap_apply, hc, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by simp only [ite_eq_left hi, mul_smul]; exact smul_comm _ _ _

theorem eigen_expansion [Infinite K] (V : G.Representation M) (x : M) :
    ∃ (S : Finset (Lattice r)) (v : Lattice r → M),
      (∀ i u, Representation.onPoints V (T.τ u) (v i) = (character i u : K) • v i) ∧
      (∀ i ∉ S, v i = 0) ∧ ∑ i ∈ S, v i = x := by
  classical
  let π := Representation.onPoints V
  obtain ⟨S, v, hv⟩ := T.expand (V.coact x)
  have he (t : TorusPoints K r) : ∑ i ∈ S, (character i t : K) • v i = π (T.τ t) x :=
    hv S (Finset.Subset.refl _) t
  refine ⟨S, (fun i => if i ∈ S then v i else 0), ?_, fun i h => ite_eq_right h, ?_⟩
  · intro i u
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      apply coefficient_eq (K := K) S (fun j => π (T.τ u) (v j))
        (fun j => (character j u : K) • v j) _ i hi
      intro t
      calc
        _ = π (T.τ u) (∑ j ∈ S, (character j t : K) • v j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
        _ = π (T.τ (u*t)) x := by rw [he, map_mul, map_mul, mul_apply_eq_comp]
        _ = _ := by
          rw [← he, mul_comm u]
          exact Finset.sum_congr rfl fun j _ => by rw [character_mul, Units.val_mul, mul_smul]
    · simp only [ite_eq_right hi, map_zero, smul_zero]
  · rw [← show π (T.τ 1) x = x by rw [map_one, map_one, one_apply_eq_self], ← he]
    exact Finset.sum_congr rfl fun i hi => by simp only [ite_eq_left hi, character_one, Units.val_one, one_smul]

end Torus

namespace Flag.Data
variable [Infinite K] {F : G.Flag} (d : F.Data) (V : G.Representation M)

theorem eig_iff {i : F.P} {x : M} :
    x ∈ d.weights.eig (Representation.onPoints V) i ↔
      ∀ t, Representation.onPoints V (F.T.τ t) x = (character i t : K) • x := by
  constructor
  · intro h t
    exact (h _ ⟨t, rfl⟩).trans (congrArg (· • x) (F.T.χ_apply _ _))
  · rintro h _ ⟨t, rfl⟩
    exact (h t).trans (congrArg (· • x) (F.T.χ_apply _ _).symm)

/-- A theorem for arbitrary rational modules, including infinite ones. -/
theorem split : d.weights.Split (Representation.onPoints V) := by
  intro x
  obtain ⟨S, v, he, hz, ht⟩ := F.T.eigen_expansion V x
  exact ⟨S, v, fun i => (d.eig_iff V).mpr (he i), hz, ht⟩

end Flag.Data
end
end CharTwo.AffineGroup
