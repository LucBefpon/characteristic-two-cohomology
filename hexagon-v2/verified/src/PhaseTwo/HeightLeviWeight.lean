import PhaseTwo.HeightLeviDominant

/-! # Weight-by-weight bounds for restriction along a closed immersion of equal rank -/

namespace PhaseTwo.HeightLevi
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {V : G.Representation M} {W : H.Representation N} {f : M →ₗ[K] N}
    (hf : ∀ (g : H.Point K) (x : M), W.onPoints g (f x) = f (V.onPoints (ι.point g) x))

section
variable [Infinite K] (h : Matches ι e) (d : F.Data) (u : P.Data)
include hf h

theorem weight {a : F.P} {x : M} (hx : x ∈ u.weight V (e a)) : f x ∈ d.weight W a := by
  apply (d.eig_iff W).mpr
  intro t
  rw [hf,h,(u.eig_iff V).mp hx,character_pull,LinearEquiv.coe_coe,e.symm_apply_apply,map_smul]

/-- The weight projection in the image lifts to the corresponding weight
in the source, without any injectivity or surjectivity hypothesis on f. -/
theorem projection (a : F.P) (x : M) :
    (d.split W).proj a (f x) = f ((u.split V).proj (e a) x) := by
  rw [← (u.split V).sum_proj x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨c,rfl⟩ := e.surjective b
  have hx := (u.split V).weight_proj (e c) x
  have hy := weight hf h d u hx
  by_cases he : a = c
  · subst a
    rw [(d.split W).proj_same hy,(u.split V).proj_same hx]
  rw [(d.split W).proj_other he hy,
    (u.split V).proj_other (fun h => he (e.injective h)) hx,map_zero]

theorem weight_lift {a : F.P} {m : ℤ} {y : N}
    (hy : y ∈ (u.W V m).map f) (ha : y ∈ d.weight W a) :
    ∃ x ∈ u.W V m, x ∈ u.weight V (e a) ∧ f x = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact ⟨(u.split V).proj (e a) x,(u.split V).proj_mem
    (fun g _ => (u.split V).level_stable m g) hx _, (u.split V).weight_proj _ _,
    (projection hf h d u a x).symm.trans ((d.split W).proj_same ha)⟩

end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

variable (redH : H.Reductive) (redG : G.Reductive)
    (hi : ι.ClosedImmersion) (h : Matches ι e) (d : F.Data) (u : P.Data)

include hf h redG
omit [Algebra.FiniteType K A] in
theorem weight_bound {a : F.P} {m : ℤ} {y : N}
    (hy : y ∈ (u.W V m).map f) (ha : y ∈ d.weight W a) (hn : y ≠ 0) :
    absolute u (e a) ≤ m := by
  obtain ⟨x,hx,hw,rfl⟩ := weight_lift hf h d u hy ha
  exact W_absolute redG u V hx hw (fun he => hn (he ▸ map_zero f))

include redH hi

theorem weight_bound_exact {a : F.P} {m : ℤ} {y : N}
    (hy : y ∈ (u.W V m).map f) (ha : y ∈ d.weight W a) (hn : y ≠ 0) :
    absolute d a + ∑ b ∈ outside d u e, |Lattice.pair (e a) (u.coroot b)| ≤ m := by
  rw [← absolute_split redH redG hi h d u]
  exact weight_bound hf redG h d u hy ha hn

theorem top_weight {a : F.P} {m : ℤ} {y : N}
    (hy : y ∈ (u.W V m).map f) (ha : y ∈ d.weight W a) (hn : y ≠ 0) (ht : d.height a = m) :
    d.Dominant a ∧ ∀ b ∈ outside d u e, Lattice.pair (e a) (u.coroot b) = 0 := by
  apply (height_equal redH redG hi h d u a).mp
  exact le_antisymm ((le_absolute d a).trans (absolute_le redH redG hi h d u a))
    ((weight_bound hf redG h d u hy ha hn).trans ht.ge)

theorem image_le (m : ℤ) : (u.W V m).map f ≤ d.W W m := by
  apply d.W_maximal
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,(u.split V).level_stable m (ι.point g) x hx,(hf g x).symm⟩
  intro a y hy ha hn
  exact (le_absolute d a).trans ((absolute_le redH redG hi h d u a).trans
    (weight_bound hf redG h d u hy ha hn))

end
end PhaseTwo.HeightLevi
