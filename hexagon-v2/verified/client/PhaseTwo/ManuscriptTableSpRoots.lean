import Extension.WeylInvolutions

/-! # §9, the based root system for the symplectic table -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}

namespace Sp

/-- Character lattice and positive tangent roots of the simply connected
based group of type C₂, in the e₁,e₂ coordinates of the diagonal torus.
No coroot, longest element or numerical table entry is input. -/
def positives : Finset (ℤ × ℤ) := {(1,-1),(0,2),(1,1),(2,0)}

structure Based (d : F.Data) where
  coord : F.P ≃ₗ[ℤ] (ℤ × ℤ)
  positive : ∀ x, x ∈ d.roots ↔ coord x ∈ positives

namespace Based
variable (B : Based d)

def α : F.P := B.coord.symm (1,-1)
def β : F.P := B.coord.symm (0,2)
def ω₁ : F.P := B.coord.symm (1,0)
def ω₂ : F.P := B.coord.symm (1,1)
def θ : F.P := B.coord.symm (2,0)

@[simp] theorem α_eq : B.coord B.α = (1,-1) := B.coord.apply_symm_apply _
@[simp] theorem β_eq : B.coord B.β = (0,2) := B.coord.apply_symm_apply _
@[simp] theorem ω₁_eq : B.coord B.ω₁ = (1,0) := B.coord.apply_symm_apply _
@[simp] theorem ω₂_eq : B.coord B.ω₂ = (1,1) := B.coord.apply_symm_apply _
@[simp] theorem θ_eq : B.coord B.θ = (2,0) := B.coord.apply_symm_apply _

theorem α_mem : B.α ∈ d.roots := (B.positive _).mpr (by rw [B.α_eq]; decide)
theorem β_mem : B.β ∈ d.roots := (B.positive _).mpr (by rw [B.β_eq]; decide)
theorem ω₂_mem : B.ω₂ ∈ d.roots := (B.positive _).mpr (by rw [B.ω₂_eq]; decide)
theorem θ_mem : B.θ ∈ d.roots := (B.positive _).mpr (by rw [B.θ_eq]; decide)

theorem β_double : ∃ x, B.β = x+x := by
  refine ⟨B.coord.symm (0,1),B.coord.injective ?_⟩
  rw [map_add,B.β_eq,LinearEquiv.apply_symm_apply]
  decide

theorem α_odd : ¬ ∃ x, B.α = x+x := by
  rintro ⟨x,hx⟩
  have h : (B.coord B.α).1 = (B.coord (x+x)).1 := congrArg (fun z => (B.coord z).1) hx
  rw [B.α_eq,map_add,Prod.fst_add] at h
  change (1 : ℤ) = _ at h
  omega

include B in
theorem N_eq : d.N = 4 := by
  have he : d.roots.image B.coord = positives := by
    ext z
    obtain ⟨u,rfl⟩ := B.coord.surjective z
    rw [← B.positive,Finset.mem_image]
    exact ⟨fun ⟨y,hy,he⟩ => B.coord.injective he ▸ hy,fun h => ⟨u,h,rfl⟩⟩
  rw [Data.N,← Finset.card_image_of_injective d.roots B.coord.injective,he]
  decide

private theorem simple_test : ∀ x ∈ positives, (∀ y ∈ positives, ∀ z ∈ positives, y+z ≠ x) ↔
    x = (1,-1) ∨ x = (0,2) := by decide

theorem simple : simpleRoots d.roots = {B.α,B.β} := by
  ext x
  rw [mem_simpleRoots,Finset.mem_insert,Finset.mem_singleton]
  by_cases hx : x ∈ d.roots
  · rw [and_iff_right hx,← show B.coord x = B.coord B.α ↔ x = B.α from B.coord.injective.eq_iff,
      ← show B.coord x = B.coord B.β ↔ x = B.β from B.coord.injective.eq_iff,
      B.α_eq,B.β_eq,← simple_test _ ((B.positive x).mp hx)]
    constructor
    · intro h y hy z hz
      obtain ⟨v,rfl⟩ := B.coord.surjective y
      obtain ⟨u,rfl⟩ := B.coord.surjective z
      rw [← map_add]
      exact fun he => h _ ((B.positive v).mpr hy) _ ((B.positive u).mpr hz) (B.coord.injective he)
    intro h y hy z hz he
    apply h _ ((B.positive y).mp hy) _ ((B.positive z).mp hz)
    rw [← map_add,he]
  exact iff_of_false (fun h => hx h.1) (fun h => hx (h.elim
    (fun e => e.symm ▸ B.α_mem) (fun e => e.symm ▸ B.β_mem)))

theorem simple_α : B.α ∈ simpleRoots d.roots := by rw [B.simple]; exact Finset.mem_insert_self _ _
theorem simple_β : B.β ∈ simpleRoots d.roots := by rw [B.simple]; simp

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
