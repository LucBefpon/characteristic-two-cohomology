import CharTwo.SymbolIntegralHopf

/-!
# Integral character projections on both fibers

A split torus has the same character lattice over the two fields.
Laurent coefficients of the integral translation formula give the
simultaneous integral preimages of all left, right and product character
projections. The proof compares finite expansions by character
independence on the actual embedded torus.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.Integral CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A M : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module K M]
  {G : AffineGroup K A} {r : ℕ}

namespace Torus
variable [Infinite K] (T : G.Torus r) (height : Lattice r → ℤ)

/-- Only the torus is used here. Its own two unipotent subgroups are
trivial. No raising or lowering result is used for the generic fiber. -/
def weightData : Weights K (G.Point K) (Lattice r) where
  torus := T.τ.range
  upper := {1}
  lower := {1}
  χ := T.χ
  ht := height
  separate := T.separate

theorem units : (T.weightData height).UnitLaws where
  torus := T.τ.range.one_mem
  upper := rfl
  lower := rfl
  χ i := by
    change T.χ i 1 = 1
    rw [← T.τ.map_one,T.χ_apply,character_one,Units.val_one]

theorem torusSplit : (T.weightData height).Split G.regularL := by
  have h : (T.weightData height).Split (Representation.onPoints G.rightRegular.rep) := by
    intro x
    obtain ⟨S,v,he,hz,hv⟩ := T.eigen_expansion G.rightRegular.rep x
    refine ⟨S,v,?_,hz,hv⟩
    rintro i _ ⟨u,rfl⟩
    exact (he i u).trans (congrArg (· • v i) (T.χ_apply _ _).symm)
  rw [G.rightRegular_points] at h
  exact h.image G.σ.toLinearMap (fun t _ => G.regular_inv' t) G.involutive.surjective

variable {π : Action K (G.Point K) M}

theorem expansion_proj (s : (T.weightData height).Split π) (x : M)
    (S : Finset (Lattice r)) (v : Lattice r → M)
    (h : ∀ U : Finset (Lattice r), S ⊆ U → ∀ t,
      π (T.τ t) x = ∑ i ∈ U, (character i t : K) • v i) (i : Lattice r) :
    s.proj i x = v i := by
  classical
  let U := insert i (S ∪ s.support x)
  have hs : S ⊆ U := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hx : s.support x ⊆ U := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  apply coefficient_eq (K := K) U (fun j => s.proj j x) v _ i (Finset.mem_insert_self _ _)
  intro t
  rw [← h U hs]
  have hu : ∑ j ∈ U, s.proj j x = x :=
    (Finset.sum_subset hx (fun _ _ hj => s.zero_outside hj)).symm.trans (s.sum_proj _)
  conv_rhs => rw [← hu,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he := s.weight_proj j x
  have hz := ((T.weightData height).mem_eig _).mp he (T.τ t) ⟨t,rfl⟩
  change _ = T.χ j _ • _ at hz
  rw [T.χ_apply] at hz
  exact hz.symm

end Torus

private theorem integral_expand {J : Type} [Fintype J] (S : J → Finset (Lattice r))
    (c : J → Lattice r → ℤ) (v : J → M) (U : Finset (Lattice r))
    (hu : (Finset.univ.biUnion S) ⊆ U) (t : TorusPoints K r) :
    ∑ j, (∑ i ∈ S j, (c j i : K) * (character i t : K)) • v j =
      ∑ i ∈ U, (character i t : K) •
        ∑ j, (if i ∈ S j then c j i else 0) • v j := by
  classical
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := U)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : S j ⊆ U := fun i hi => hu (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩)
  rw [← Finset.sum_subset hs (fun i _ hi => by rw [ite_eq_right hi,zero_smul,smul_zero]),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_left hi,← Int.cast_smul_eq_zsmul K,smul_smul,mul_comm]

namespace IntegralHopf
variable {L B ι : Type} [AddCommGroup L] [CommRing B] [Algebra ℚ B] [Infinite K]
  {H : AffineGroup ℚ B} {D : Model K L B A ι} {T₀ : H.Torus r} {T : G.Torus r}
  (h : IntegralHopf D T₀ T) (height : Lattice r → ℤ)
include h

theorem projection {ρ : Action ℚ (H.Point ℚ) B} {π : Action K (G.Point K) A}
    (tr : IntegralTranslation D ρ π) (s₀ : (T₀.weightData height).Split ρ)
    (s : (T.weightData height).Split π) (a : L) (i : Lattice r) :
    ∃ b : L, s₀.proj i (D.q a) = D.q b ∧ s.proj i (D.red a) = D.red b := by
  classical
  obtain ⟨n,x,y,hq,hr⟩ := tr a
  choose S c hc using (fun j => h.restrict (x j))
  let v (i : Lattice r) := ∑ j, (if i ∈ S j then c j i else 0) • y j
  refine ⟨v i,?_,?_⟩
  · apply T₀.expansion_proj height s₀ (D.q a) (Finset.univ.biUnion S) (fun k => D.q (v k))
    intro U hu t
    rw [hq]
    simp only [(fun j => (hc j).1 t),v,map_sum,map_zsmul]
    exact integral_expand S c _ U hu t
  · apply T.expansion_proj height s (D.red a) (Finset.univ.biUnion S) (fun k => D.red (v k))
    intro U hu t
    rw [hr]
    simp only [(fun j => (hc j).2 t),v,map_sum,map_zsmul]
    exact integral_expand S c _ U hu t

abbrev biSplit {C R : Type} [Field C] [Infinite C] [CommRing R] [Algebra C R]
    {J : AffineGroup C R} (S : J.Torus r) (ht : Lattice r → ℤ) :=
  bi_split (S.torusSplit ht) (S.units ht)

theorem both_projection (a : L) (i : Lattice r × Lattice r) :
    ∃ b : L, (biSplit T₀ height).proj i (D.q a) = D.q b ∧
      (biSplit T height).proj i (D.red a) = D.red b := by
  obtain ⟨b,hq,hr⟩ := h.projection height h.right (right_split (T₀.torusSplit height))
    (right_split (T.torusSplit height)) a i.2
  obtain ⟨c,hc,hc'⟩ := h.projection height h.left (T₀.torusSplit height) (T.torusSplit height) b i.1
  refine ⟨c,?_,?_⟩
  · rw [H.commutesLR.proj_apply (T₀.units height) (T₀.torusSplit height) (right_split (T₀.torusSplit height)),hq,hc]
  · rw [G.commutesLR.proj_apply (T.units height) (T.torusSplit height) (right_split (T.torusSplit height)),hr,hc']

end IntegralHopf
end
end CharTwo.AffineGroup
