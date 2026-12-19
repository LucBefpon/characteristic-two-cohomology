import CharTwo.SymbolWeightMinor

/-!
# Trivial character action of the normalizer preserving the upper subgroup

Every torus character occurs in the left regular representation.
A nonfixed character would have strictly increasing heights along
its normalizer orbit, contradicting finiteness of that orbit. This
argument is independent of existence theorems for induced modules.
-/
namespace CharTwo.AffineGroup.Flag
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {w : Module.End ℤ F.P} {z : G.Point K}

theorem Data.regular_weight (d : F.Data) (i : F.P) :
    ∃ a : A, a ∈ d.weights.eig G.regularL i ∧ a ≠ 0 := by
  classical
  obtain ⟨b,hb⟩ := F.T.character_regular i
  let a := G.σ b
  let p := d.regular_split
  let S := (p.support a).filter fun j => p.proj j a ≠ 0
  have hs : ∑ j ∈ S, p.proj j a = a := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans (p.sum_proj a)
    intro j hj hj'
    exact not_not.mp fun hn => hj' (Finset.mem_filter.mpr ⟨hj,hn⟩)
  have he : i ∈ S := by
    apply Lattice.present (K := K) (c := fun j => G.ε (p.proj j a))
    intro t
    have hχ (j : F.P) : G.regularL (F.T.τ t) (p.proj j a) =
        (character j t : K) • p.proj j a := by
      have hw := (d.weights.mem_eig _).mp (p.weight_proj j a) (F.T.τ t) ⟨t,rfl⟩
      change _ = F.T.χ j (F.T.τ t) • _ at hw
      rwa [F.T.χ_apply] at hw
    have h₁ : G.ε (G.regularL (F.T.τ t) a) = (character i t : K) := by
      rw [← G.regular_one,G.regular_left,mul_one,G.regular_apply]
      change (F.T.τ t)⁻¹.eval (G.σ b) = _
      rw [← Point.inv_eval,inv_inv,hb]
    rw [← hs] at h₁
    simpa only [map_sum,hχ,map_smul] using h₁
  exact ⟨_,p.weight_proj _ _,(Finset.mem_filter.mp he).2⟩

theorem Implements.fixes_all (hz : F.Implements z w) (hw : Function.Injective w)
    (hd : F.DenseProduct) (h : d.ContractsBoth) (hu : ∀ u ∈ F.U, z⁻¹*u*z ∈ F.U)
    (x : F.P) : w x = x := by
  by_contra hn
  have hne (n : ℕ) : w ((w ^ n) x) ≠ (w ^ n) x := by
    induction n with
    | zero => exact hn
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact fun he => ih (hw he)
  have hinc : StrictMono (fun n : ℕ => d.height ((w ^ n) x)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [pow_succ',mul_apply_eq_comp]
    obtain ⟨a,ha,ha'⟩ := d.regular_weight ((w ^ n) x)
    exact hz.height_move hd h hu ha ha' (hne n)
  let _ := F.normalizer_finite
  let P (n : ℕ) : F.normalizerMaps := ⟨w^n,F.normalizerMaps.pow_mem ⟨z,hz⟩ _⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite P
  exact hmn (hinc.injective (congrArg (fun u : F.normalizerMaps => d.height (u.val x)) he))

end
end CharTwo.AffineGroup.Flag
