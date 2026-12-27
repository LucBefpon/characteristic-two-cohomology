import PhaseTwo.RepStabilizer

/-!
# The fixed subtorus of an involution

Factor the character norm through its free integral image. The image torus
on geometric points is the fixed group of the normalizer on the maximal
torus. This statement concerns points and allows a non-smooth scheme
fixed group.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}


def fixed_torus (F : G.Flag) (n : G.Point K) : Subgroup (G.Point K) :=
  F.T.τ.range ⊓ Subgroup.centralizer ({n} : Set (G.Point K))

def moving_group (F : G.Flag) (n : G.Point K) : Subgroup (G.Point K) :=
  neutral (Subgroup.centralizer (fixed_torus F n : Set (G.Point K)))

theorem norm_quotient {r : ℕ} (w : CharTwo.Lattice r ≃ₗ[ℤ] CharTwo.Lattice r) :
    ∃ s, ∃ π : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s,
      Function.Surjective π ∧ ∃ j : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice r,
      Function.Injective j ∧ ∀ a, j (π a) = a + w a := by
  let f := LinearMap.id + w.toLinearMap
  let M := LinearMap.range f
  let b := Module.finBasis ℤ M
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  refine ⟨_,b.equivFun.toLinearMap.comp f.rangeRestrict,b.equivFun.surjective.comp hs,
    M.subtype.comp b.equivFun.symm.toLinearMap,
    Subtype.val_injective.comp b.equivFun.symm.injective,fun a => ?_⟩
  change (b.equivFun.symm (b.equivFun (f.rangeRestrict a))).val = _
  rw [b.equivFun.symm_apply_apply]
  rfl

omit [Algebra.FiniteType K A] in
theorem fixed_quotient {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    (hn : F.Implements n w.toLinearMap) (hi : w.symm = w) :
    ∃ s, ∃ π : F.P →ₗ[ℤ] CharTwo.Lattice s, ∃ hπ : Function.Surjective π,
      (∀ a, π a = 0 ↔ w a = -a) ∧
      (subtorus F.T hπ).τ.range = fixed_torus F n := by
  obtain ⟨s,π,hπ,j,hj,he⟩ := norm_quotient w
  have hker (a : F.P) : π a = 0 ↔ w a = -a := by
    rw [← hj.eq_iff,he,map_zero,add_comm,eq_neg_iff_add_eq_zero]
  refine ⟨s,π,hπ,hker,?_⟩
  ext g
  constructor
  · rintro ⟨v,rfl⟩
    rw [subtorus_at]
    refine ⟨⟨_,rfl⟩,fixed_iff.mpr ?_⟩
    obtain ⟨u,hu,hu'⟩ := hn (pullPoints K π v)
    rw [hu]
    apply congrArg F.T.τ
    apply Lattice.character_separates_points
    intro a
    have hsq := w.symm_apply_apply a
    rw [hi] at hsq
    have ha : π (w a) = π a := hj (by rw [he,he,hsq,add_comm])
    rw [← hu',LinearEquiv.coe_coe,character_pull,character_pull,ha]
  rintro ⟨hg,hc⟩
  obtain ⟨u,hu,hu'⟩ := F.T.pow_surjective (M := 2) (by decide) hg
  have hu'' : n⁻¹ * u * n = u := by
    apply torus_square_injective F.T (conjugated_torus hn hu) hu
    rw [← conjugate_at,← map_pow,hu',conjugate_at,fixed_iff.mp hc]
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨v',hv',hv⟩ := hn v
  have hvv : v' = v := F.T.injective (hv'.symm.trans hu'')
  subst v'
  refine ⟨pullPoints K j v,?_⟩
  rw [subtorus_at,← hu',← map_pow]
  apply congrArg F.T.τ
  apply Lattice.character_separates_points
  intro a
  rw [character_pull,character_pull,he,character_add,sq,character_mul]
  exact congrArg (character a v * ·) (hv a)


end PhaseTwo.Rep
