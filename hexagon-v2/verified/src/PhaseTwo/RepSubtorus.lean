import PhaseTwo.RepFace

/-!
# The subtorus cut out by a cocharacter

The image of the integral pairing with μ is free. Use its basis to form
a surjective lattice map. Its dual embeds a torus, including the rank
zero case, without requiring the original cocharacter to be primitive.
We record which parameters and which tangent weights occur in its
connected centralizer.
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

theorem pairing_quotient {r : ℕ} (μ : CharTwo.Lattice r) :
    ∃ s, ∃ π : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s,
      Function.Surjective π ∧ ∀ a, π a = 0 ↔ Lattice.pair a μ = 0 := by
  let f : CharTwo.Lattice r →ₗ[ℤ] ℤ :=
    { toFun := fun a => Lattice.pair a μ
      map_add' := fun a b => add_pair a b μ
      map_smul' := fun z a => smul_pair z a μ }
  let M := LinearMap.range f
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  let b := Module.finBasis ℤ M
  refine ⟨_,b.equivFun.toLinearMap.comp f.rangeRestrict,b.equivFun.surjective.comp hs,fun a => ?_⟩
  change b.equivFun (f.rangeRestrict a) = 0 ↔ _
  rw [map_eq_zero_iff _ b.equivFun.injective]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

variable {r s : ℕ} {π : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s}

def subtorus (T : G.Torus r) (hs : Function.Surjective π) : G.Torus s :=
  Torus.ofCoordinates _ (T.restrict_laurent π) (fun i => by
    obtain ⟨a,ha⟩ := hs (unitVector i)
    exact ⟨T.charLift a,fun t => by
      rw [MonoidHom.comp_apply,T.charLift_eval,character_pull,ha,character_unit]⟩)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem subtorus_at (T : G.Torus r) (hs : Function.Surjective π) (t : TorusPoints K s) :
    (subtorus T hs).τ t = T.τ (pullPoints K π t) := rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem torus_subcentral (T : G.Torus r) (hs : Function.Surjective π) :
    T.τ.range ≤ (subtorus T hs).central ⊤ := by
  rw [Torus.central_top]
  apply subset_neutral _ T.connected_points (Subgroup.one_mem _)
  rintro _ ⟨t,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨u,rfl⟩
  rw [subtorus_at,← map_mul,mul_comm,map_mul]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem line_subcentral {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    {a : F.P} (ha : π a = 0) (q : F.Parameter a) (x : K) :
    q.u x ∈ (subtorus F.T hs).central ⊤ := by
  rw [Torus.central_top]
  refine subset_neutral ?_ q.connected_line ⟨0,q.zero⟩ (show q.u x ∈ Set.range q.u from ⟨x,rfl⟩)
  rintro _ ⟨y,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨t,rfl⟩
  rw [subtorus_at]
  have h := q.scales (pullPoints K π t) y
  rw [character_pull,ha,character_zero,Units.val_one,one_mul] at h
  exact mul_inv_eq_iff_eq_mul.mp h

omit [Algebra.FiniteType K A] in
theorem reflection_subcentral {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    {a : F.P} (ha : π a = 0) (q : d.Root a) : q.n ∈ (subtorus F.T hs).central ⊤ := by
  rw [q.representative]
  have hp := line_subcentral hs ha q.plus 1
  have hm := line_subcentral hs (show π (-a) = 0 by rw [map_neg,ha,neg_zero]) q.minus 1
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hp hm) hp

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem central_ad (T : G.Torus r) {v : G.lie}
    (hv : v ∈ subgroupLie (T.central ⊤)) (t : TorusPoints K r) :
    localAd (T.τ t) v = v := by
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [localAd,Hom.tangent_apply]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hv
  intro y hy
  have he := Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hy) (T.τ t) ⟨t,rfl⟩
  rw [map_sub,← Hom.point_eval,conjugate_at,inv_inv,he,mul_inv_cancel_right,sub_self]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem subcentral_weight (T : G.Torus r) (hs : Function.Surjective π)
    {i : CharTwo.Lattice r} {v : G.lie} (hv : v ∈ subgroupLie ((subtorus T hs).central ⊤))
    (hw : T.Weight i v) (hne : v ≠ 0) : π i = 0 := by
  by_contra hz
  obtain ⟨t,ht⟩ := separate (K := K) hz
  have he := central_ad _ hv t
  rw [subtorus_at,hw,character_pull] at he
  apply ht
  rw [character_zero]
  exact Units.ext (smul_left_injective K hne (he.trans (one_smul K v).symm))

end PhaseTwo.Rep
