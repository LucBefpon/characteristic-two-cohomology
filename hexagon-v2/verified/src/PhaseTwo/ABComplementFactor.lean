import PhaseTwo.ABComplementCharacters

/-! # Factoring a Laurent family through its character lattice -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {s : ℕ} {f : TorusPoints K r →* G.Point K}


theorem image_lattice (f : TorusPoints K r →* G.Point K) :
    ∃ (s : ℕ) (j : Lattice s →ₗ[ℤ] Lattice r), Function.Injective j ∧
      ∀ i, i ∈ imageCharacters f ↔ ∃ b, j b = i := by
  let W := (imageCharacters f).toIntSubmodule
  let b := Module.finBasis ℤ W
  let j := W.subtype.comp b.equivFun.symm.toLinearMap
  refine ⟨_,j,Subtype.val_injective.comp b.equivFun.symm.injective,fun i => ?_⟩
  constructor
  · intro hi
    exact ⟨b.equivFun ⟨i,hi⟩,congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩
  rintro ⟨a,rfl⟩
  exact (b.equivFun.symm a).property

variable [Infinite K] {j : Lattice s →ₗ[ℤ] Lattice r}

theorem factor_support (hf : Torus.LaurentFamily f)
    (hj : ∀ i, i ∈ imageCharacters f ↔ ∃ b, j b = i) (a : A) :
    ∃ (E : Finset (Lattice s)) (d : Lattice s → K), ∀ t,
      (f t).eval a = ∑ i ∈ E, d i * (character i (pullPoints K j t) : K) := by
  classical
  obtain ⟨S,c,hs,h⟩ := restricted_support hf a
  let g := Function.invFun j
  have hg (i) (hi : i ∈ S) : j (g i) = i := Function.invFun_eq ((hj i).mp (hs i hi))
  have hi : Set.InjOn g (S : Set (Lattice r)) := by
    intro i hi i' hi' he
    exact (hg i hi).symm.trans ((congrArg j he).trans (hg i' hi'))
  refine ⟨S.image g,fun k => c (j k),fun t => ?_⟩
  rw [h,Finset.sum_image hi]
  exact Finset.sum_congr rfl fun i hm => by simp only [character_pull,hg _ hm]

theorem factor_torus (hf : Torus.LaurentFamily f)
    (hj : ∀ i, i ∈ imageCharacters f ↔ ∃ b, j b = i)
    (ho : Function.Surjective (pullPoints K j)) :
    ∃ T : G.Torus s, ∀ t, T.τ (pullPoints K j t) = f t := by
  have ho' := ho
  choose g hg using ho'
  let v := fun t => f (g t)
  have hv (t) : v (pullPoints K j t) = f t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    obtain ⟨E,c,h⟩ := factor_support hf hj a
    rw [show v = _ from rfl,h,h,hg]
  let q : TorusPoints K s →* G.Point K :=
    { toFun := v
      map_one' := by simpa only [map_one] using hv 1
      map_mul' t u := by
        obtain ⟨z,rfl⟩ := ho t
        obtain ⟨w,rfl⟩ := ho u
        rw [← map_mul,hv,hv,hv,map_mul] }
  have hreg : Torus.LaurentFamily q := by
    intro a
    obtain ⟨E,c,h⟩ := factor_support hf hj a
    refine ⟨E,c,fun t => ?_⟩
    change (f (g t)).eval a = _
    rw [h,hg]
  have hcoord (i : Fin s) : ∃ a, ∀ t, (q t).eval a = (t i : K) := by
    obtain ⟨a,ha⟩ := (hj _).mpr ⟨unitVector i,rfl⟩
    refine ⟨a,fun t => ?_⟩
    change (f (g t)).eval a = _
    rw [ha,← character_pull,hg,character_unit]
  exact ⟨Torus.ofCoordinates q hreg hcoord,hv⟩

omit [Infinite K] in
theorem image_torus [IsAlgClosed K] (hf : Torus.LaurentFamily f) :
    ∃ (s : ℕ) (T : G.Torus s), f.range = T.τ.range := by
  obtain ⟨s,j,hi,hj⟩ := image_lattice f
  have ho := pull_onto K hi
  obtain ⟨T,h⟩ := factor_torus hf hj ho
  refine ⟨s,T,le_antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,h t⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,rfl⟩ := ho t
  exact ⟨_,(h u).symm⟩

end
end PhaseTwo.ABComplement
