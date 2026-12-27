import PhaseTwo.CoverContinuous

/-!
# Interpolating finitely determined functions on scalar automorphisms

Only finiteness of the orbit of each scalar is used. This supplies
the reduced part of the descent datum, before the étale lifting step.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

def specialize (σ : L ≃ₐ[K] L) (B : Type) [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B] : L ⊗[K] B →ₐ[K] B :=
  productMap ((IsScalarTower.toAlgHom K L B).comp σ.toAlgHom) (AlgHom.id K B)

theorem specialize_tmul (σ : L ≃ₐ[K] L) (c : L) (b : B) :
    specialize σ B (c ⊗ₜ[K] b) = algebraMap L B (σ c) * b :=
  productMap_apply_tmul _ _ _ _

theorem specialize_right (σ : L ≃ₐ[K] L) (b : B) :
    specialize σ B (1 ⊗ₜ[K] b) = b := by
  rw [specialize_tmul,map_one,map_one,one_mul]

theorem specialize_left (σ : L ≃ₐ[K] L) (c : L) :
    specialize σ B (c ⊗ₜ[K] (1 : B)) = algebraMap L B (σ c) := by
  rw [specialize_tmul,mul_one]

theorem separate_values {s : Set L} (i j : s → L) (hne : i ≠ j) :
    ∃ t : L ⊗[K] B, ∀ σ : L ≃ₐ[K] L,
      ((fun c : s => σ c) = i → specialize σ B t = 1) ∧
      ((fun c : s => σ c) = j → specialize σ B t = 0) := by
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hne
  let l := i c - j c
  refine ⟨((c.val ⊗ₜ[K] (1 : B)) - (1 ⊗ₜ[K] algebraMap L B (j c))) *
    (1 ⊗ₜ[K] algebraMap L B l⁻¹),fun σ => ?_⟩
  rw [map_mul,map_sub,specialize_left,specialize_right,specialize_right,← map_sub,← map_mul]
  constructor
  · intro h
    have e : σ c.val = i c := congrFun h c
    rw [e,mul_inv_cancel₀ (sub_ne_zero.mpr hc),map_one]
  intro h
  have e : σ c.val = j c := congrFun h c
  rw [e,sub_self,zero_mul,map_zero]

theorem interpolate_finite {s : Set L} {I : Type} [Finite I] (d : I → s → L)
    (hd : Function.Injective d) (u : I → B) :
    ∃ t : L ⊗[K] B, ∀ (σ : L ≃ₐ[K] L) (i : I),
      (fun c : s => σ c) = d i → specialize σ B t = u i := by
  classical
  let := Fintype.ofFinite I
  have h (i j : I) : ∃ v : L ⊗[K] B, ∀ σ : L ≃ₐ[K] L,
      ((fun c : s => σ c) = d i → specialize σ B v = 1) ∧
      (i ≠ j → (fun c : s => σ c) = d j → specialize σ B v = 0) := by
    by_cases he : i = j
    · exact ⟨1,fun σ => ⟨fun _ => map_one _,fun hn => (hn he).elim⟩⟩
    obtain ⟨v,hv⟩ := separate_values (K := K) (B := B) (d i) (d j) (hd.ne he)
    exact ⟨v,fun σ => ⟨(hv σ).1,fun _ => (hv σ).2⟩⟩
  choose v hv using h
  refine ⟨∑ i, (∏ j, v i j) * (1 ⊗ₜ[K] u i),fun σ i hi => ?_⟩
  simp only [map_sum,map_mul,map_prod,specialize_right]
  rw [Finset.sum_eq_single i]
  · rw [Finset.prod_eq_one (fun j _ => (hv i j σ).1 hi),one_mul]
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ((hv j i σ).2 hj hi),zero_mul]
  simp

variable [Normal K L]

theorem finite_values (c : L) : (Set.range (fun σ : L ≃ₐ[K] L => σ c)).Finite := by
  classical
  refine (((minpoly K c).aroots L).toFinset.finite_toSet).subset ?_
  rintro _ ⟨σ,rfl⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_aroots]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c),?_⟩
  rw [← minpoly.algHom_eq σ.toAlgHom σ.injective c]
  exact minpoly.aeval _ _

theorem interpolate (u : (L ≃ₐ[K] L) → B) (s : Set L) (hs : s.Finite)
    (hc : ∀ σ τ : L ≃ₐ[K] L, (∀ c ∈ s, σ c = τ c) → u σ = u τ) :
    ∃ t : L ⊗[K] B, ∀ σ : L ≃ₐ[K] L, specialize σ B t = u σ := by
  let := hs.to_subtype
  let d := fun (σ : L ≃ₐ[K] L) (c : s) => σ c
  let I := Set.range d
  have hi : I.Finite := (Set.Finite.pi (fun i : s => finite_values (K := K) i.val)).subset (by
    rintro _ ⟨σ,rfl⟩ c _
    exact ⟨σ,rfl⟩)
  let := hi.to_subtype
  choose r hr using fun i : I => i.property
  obtain ⟨t,ht⟩ := interpolate_finite (K := K) (fun i : I => i.val) Subtype.val_injective
    (fun i => u (r i))
  refine ⟨t,fun σ => ?_⟩
  let i : I := ⟨d σ,σ,rfl⟩
  exact (ht σ i rfl).trans (hc _ _ fun c h => congrFun (hr i) ⟨c,h⟩)

end
end PhaseTwo.CoverField
