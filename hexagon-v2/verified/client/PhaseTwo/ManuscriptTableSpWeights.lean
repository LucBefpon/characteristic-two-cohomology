import PhaseTwo.ManuscriptTableSpLongest

/-! # §9, the two fundamental weights and their face coordinates -/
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

namespace Based
variable (B : Based d)

open CharTwo.Extension.FaceData CharTwo.Extension.OrbitGeometry

def weight (u v : ℕ) : F.P := u • B.ω₁ + v • B.ω₂

theorem weight_coordinates (u v : ℕ) : B.coord (B.weight u v) =
    ((u : ℤ)+v,(v : ℤ)) := by
  rw [weight,map_add,map_nsmul,map_nsmul,B.ω₁_eq,B.ω₂_eq]
  apply Prod.ext <;> simp

theorem unique_weights {u v s t : ℕ} (he : B.weight u v = B.weight s t) :
    u = s ∧ v = t := by
  have hh := congrArg B.coord he
  rw [B.weight_coordinates,B.weight_coordinates,Prod.mk.injEq] at hh
  omega

variable (h : d.RootSupport)
include h

theorem fundamental :
    Lattice.pair B.ω₁ (d.coroot B.α) = 1 ∧ Lattice.pair B.ω₁ (d.coroot B.β) = 0 ∧
    Lattice.pair B.ω₂ (d.coroot B.α) = 0 ∧ Lattice.pair B.ω₂ (d.coroot B.β) = 1 := by
  simp [B.pair_α h,B.pair_β h]

variable [Infinite K] (hw : ∀ i, d.w₀ i = -i)
include hw

theorem face_iff {J : Finset F.P} (hs : J ⊆ simpleRoots d.roots) (x : F.P) :
    x ∈ face d J ↔ ∃ u v : ℕ, x = B.weight u v ∧
      (B.α ∈ J → u = 0) ∧ (B.β ∈ J → v = 0) := by
  rw [mem_face,d.mem_Λ,hw,neg_neg,and_iff_right rfl]
  constructor
  · rintro ⟨hd,hz⟩
    have ha := hd _ B.α_mem
    have hb := hd _ B.β_mem
    rw [B.pair_α h] at ha
    rw [B.pair_β h] at hb
    refine ⟨((B.coord x).1-(B.coord x).2).toNat,(B.coord x).2.toNat,?_,?_,?_⟩
    · apply B.coord.injective
      rw [B.weight_coordinates]
      apply Prod.ext
      · change (B.coord x).1 = _ + _; omega
      change (B.coord x).2 = ((_ : ℕ) : ℤ); omega
    · intro hh
      have ht := hz _ hh
      rw [B.pair_α h] at ht
      omega
    intro hh
    have ht := hz _ hh
    rw [B.pair_β h] at ht
    omega
  rintro ⟨u,v,rfl,ha,hb⟩
  have h₁ : Lattice.pair (B.weight u v) (d.coroot B.α) = u := by
    rw [B.pair_α h,B.weight_coordinates]
    exact add_sub_cancel_right _ _
  have h₂ : Lattice.pair (B.weight u v) (d.coroot B.β) = v := by
    rw [B.pair_β h,B.weight_coordinates]
  constructor
  · apply dominant_of_simple_nonneg h
    intro a hm
    rw [B.simple,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · rw [h₁]; exact Int.natCast_nonneg _
    rw [h₂]; exact Int.natCast_nonneg _
  intro a hm
  have ht := hs hm
  rw [B.simple,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · rw [h₁,ha hm]; rfl
  rw [h₂,hb hm]; rfl

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
