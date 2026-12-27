import CharTwo.VertexOrbitRankMap

/-!
# Rank of a square-zero operator from a partial frame

The stable block C need only be supplemented by a half-dimensional
source W modulo C, whose image is independent modulo C. This suffices
for the rank and for equality of the image on the chosen subspace B.
-/
namespace CharTwo.AffineGroup.OrbitRank
noncomputable section
set_option autoImplicit false
open Module
variable {K V V' C W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [AddCommGroup C] [Module K C]
    [AddCommGroup W] [Module K W]

structure Full (D : V →ₗ[K] V') (B : Submodule K V) (m : ℕ) : Prop where
  rank : finrank K D.range = m
  restricted : (D.domRestrict B).range = D.range

theorem Full.borel {D : V →ₗ[K] V'} {B : Submodule K V} {m : ℕ} (h : Full D B m) :
    finrank K (D.domRestrict B).range = m := h.restricted ▸ h.rank

variable [FiniteDimensional K V]

theorem sameRank {f : V →ₗ[K] C} {g : V →ₗ[K] W} (h : f.ker = g.ker) :
    finrank K f.range = finrank K g.range := by
  have a := f.finrank_range_add_finrank_ker
  rw [h] at a
  exact Nat.add_right_cancel (a.trans g.finrank_range_add_finrank_ker.symm)

theorem Full.of_ker {D : V →ₗ[K] V'} {B : Submodule K V} {m : ℕ} (h : Full D B m)
    {f : V →ₗ[K] W} (he : f.ker = D.ker) : Full f B m := by
  have a := (sameRank he).trans h.rank
  have b : (f.domRestrict B).ker = (D.domRestrict B).ker := by
    rw [LinearMap.ker_domRestrict,LinearMap.ker_domRestrict,he]
  refine ⟨a,Submodule.eq_of_le_of_finrank_eq ?_ ((sameRank b).trans (h.borel.trans a.symm))⟩
  exact LinearMap.range_comp_le_range B.subtype f

theorem sup_disjoint {U U' : Submodule K V} (h : Disjoint U U') :
    finrank K ↥(U ⊔ U') = finrank K U + finrank K U' := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq U U'
  rwa [h.eq_bot,finrank_bot,add_zero] at a

variable [FiniteDimensional K C]

theorem frame (D : V →ₗ[K] V) (B : Submodule K V) (M : C →ₗ[K] V) (P : W →ₗ[K] V)
    (sq : ∀ v, D (D v) = 0) (dims : finrank K V = finrank K C + 2 * finrank K W)
    (inj : Function.Injective M) (stable : ∀ c, D (M c) ∈ M.range)
    (orth : ∀ w c, D (P w) = M c → w = 0) (pos : ∀ w, P w ∈ B)
    (hit : ∀ c, ∃ b ∈ B, D b = D (M c)) :
    Full D B (finrank K W + finrank K (D.comp M).range) := by
  have idp : Function.Injective (D.comp P) := by
    apply (injective_iff_map_eq_zero _).2
    exact fun w h => orth w 0 (h.trans (map_zero M).symm)
  have dp : Disjoint (D.comp P).range M.range := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨w,rfl⟩ ⟨c,hc⟩
    rw [orth w c hc.symm,map_zero]
  have dl : (D.comp M).range ≤ M.range := by
    rintro _ ⟨c,rfl⟩
    exact stable c
  have lo : (D.comp P).range ⊔ (D.comp M).range ≤ (D.domRestrict B).range := by
    apply sup_le
    · rintro _ ⟨w,rfl⟩
      exact ⟨⟨P w,pos w⟩,rfl⟩
    · rintro _ ⟨c,rfl⟩
      obtain ⟨b,hb,he⟩ := hit c
      exact ⟨⟨b,hb⟩,he⟩
  have hlo := Submodule.finrank_mono lo
  rw [sup_disjoint (dp.mono_right dl),LinearMap.finrank_range_of_inj idp] at hlo
  let U := M.domRestrict (D.comp M).ker
  have iu : Function.Injective U := fun _ _ h => Subtype.ext (inj h)
  have du : U.range ≤ M.range := LinearMap.range_comp_le_range _ _
  have hi : (D.comp P).range ⊔ U.range ≤ D.ker := by
    apply sup_le
    · rintro _ ⟨w,rfl⟩
      exact LinearMap.mem_ker.mpr (sq (P w))
    · rintro _ ⟨c,rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp c.property)
  have hhi := Submodule.finrank_mono hi
  rw [sup_disjoint (dp.mono_right du),LinearMap.finrank_range_of_inj idp,
    LinearMap.finrank_range_of_inj iu] at hhi
  have hb : (D.domRestrict B).range ≤ D.range := LinearMap.range_comp_le_range _ _
  have hbd := Submodule.finrank_mono hb
  have hm := (D.comp M).finrank_range_add_finrank_ker
  have hd := D.finrank_range_add_finrank_ker
  refine ⟨by omega,Submodule.eq_of_le_of_finrank_eq hb (by omega)⟩

end
end CharTwo.AffineGroup.OrbitRank
