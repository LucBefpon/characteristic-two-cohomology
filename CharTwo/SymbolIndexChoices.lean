import CharTwo.SymbolIndexCascade
import CharTwo.FlagChoices

/-!
# Independence of all choices after the flag has been fixed

The function assigning coroots may be arbitrary off the positive
roots. All assertions here use only its values on those roots.
-/

namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
  [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
  (red : G.Reductive)

namespace Data
variable (d e : F.Data)
include red

theorem index_geometry : d.RootSupport ∧ d.Expansion := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  exact ⟨(rank.spaces hr).support,(rank.spaces hr).lattice rank.central⟩

/-- The sequential recursion in the theorem statement and the
simultaneous componentwise recursion have the same unique answer. -/
theorem kostant_iff (C : Finset F.P) : d.ComponentCascade d.roots C ↔ C = d.cascade := by
  have h := (d.index_geometry red).1.component_cascade
  exact ⟨fun k => k.unique h,fun e => e ▸ h⟩

theorem cascade_eq : d.cascade = e.cascade := (d.index_geometry red).1.cascade_eq e

theorem w₀_eq : d.w₀ = e.w₀ := by
  apply LinearEquiv.ext
  intro x
  apply (show x - d.w₀ x = x - e.w₀ x → d.w₀ x = e.w₀ x from sub_right_inj.mp)
  rw [(d.index_geometry red).2 x,(e.index_geometry red).2 x]
  refine Finset.sum_congr (d.cascade_eq red e) (fun b hb => ?_)
  rw [e.coroot_eq d (e.recursion.subset hb)]

theorem η_eq : d.η = e.η := by
  exact Finset.sum_congr (d.cascade_eq red e)
    (fun _ hb => (e.coroot_eq d (e.recursion.subset hb)).symm)

theorem degree_eq : d.degree = e.degree := by
  unfold degree
  rw [d.η_eq red e]

omit red [CharP K 2] [Algebra.FiniteType K A] in
theorem twiceRho_eq : d.twiceRho = e.twiceRho :=
  Finset.sum_congr (d.roots_eq e) (fun _ hb => (e.coroot_eq d hb).symm)

omit red [CharP K 2] [Algebra.FiniteType K A] in
theorem height_eq : d.height = e.height := by
  unfold height
  rw [d.twiceRho_eq e]

omit red [CharP K 2] [Algebra.FiniteType K A] in
theorem dominant_eq : d.Dominant = e.Dominant := by
  funext a
  apply propext
  refine ⟨fun h b hb => ?_, fun h b hb => ?_⟩
  · rw [e.coroot_eq d hb]
    exact h b (e.roots_eq d ▸ hb)
  · rw [d.coroot_eq e hb]
    exact h b (d.roots_eq e ▸ hb)

theorem Γ_eq : d.Γ = e.Γ := by
  unfold Γ
  rw [d.w₀_eq red e]

theorem Λ_eq : d.Λ = e.Λ := by
  ext a
  rw [d.mem_Λ,e.mem_Λ,d.w₀_eq red e,d.dominant_eq e]

theorem r_eq : d.r = e.r := by
  unfold r
  rw [d.Γ_eq red e]

omit red [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem N_eq : d.N = e.N := congrArg Finset.card (d.roots_eq e)

theorem D_eq : d.D = e.D := by
  unfold D
  rw [d.N_eq e,d.r_eq red e]

omit red [CharP K 2] [Algebra.FiniteType K A] in
theorem weights_eq : d.weights = e.weights := by
  unfold weights
  rw [d.height_eq e]

omit red [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem nabla_eq [Infinite K] (a : F.P) : d.nabla a = e.nabla a := rfl

omit red [CharP K 2] [Algebra.FiniteType K A] in
theorem W_eq {V : Type} [AddCommGroup V] [Module K V] (ρ : G.Representation V) :
    d.W ρ = e.W ρ := by
  funext n
  apply le_antisymm
  · apply e.W_maximal ρ ((d.split ρ).level_stable n)
    intro a x hx hw hn
    rw [e.height_eq d]
    exact d.W_weight ρ hx hw hn
  · apply d.W_maximal ρ ((e.split ρ).level_stable n)
    intro a x hx hw hn
    rw [d.height_eq e]
    exact e.W_weight ρ hx hw hn

end Data

include red in
theorem Longest.unique {u v : F.P ≃ₗ[ℤ] F.P} (hu : F.Longest u) (hv : F.Longest v) :
    u = v := by
  obtain ⟨d⟩ := F.data_exists red
  let e : F.Data := { d with w₀ := u, longest := hu }
  let f : F.Data := { d with w₀ := v, longest := hv }
  exact e.w₀_eq red f

end
end CharTwo.AffineGroup.Flag
