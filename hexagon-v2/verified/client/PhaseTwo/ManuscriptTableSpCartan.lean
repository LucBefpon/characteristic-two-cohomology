import PhaseTwo.ManuscriptTableSpRoots

/-! # §9, coroot pairings from preservation of the eight roots -/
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

/-- Signed roots in diagonal coordinates. -/
def signed : Finset (ℤ × ℤ) := positives ∪ positives.image (fun x => -x)

namespace Based
variable (B : Based d)

theorem signed_iff (x : F.P) : x ∈ d.signedRoots ↔ B.coord x ∈ signed := by
  rw [d.mem_signedRoots,B.positive,B.positive,map_neg,signed,Finset.mem_union,Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun h => ⟨_,h,neg_neg _⟩,?_⟩
  rintro ⟨y,hy,he⟩
  rwa [← he,neg_neg]

theorem θ_expand : B.θ = B.α + B.α + B.β := by
  apply B.coord.injective
  rw [B.θ_eq,map_add,map_add,B.α_eq,B.β_eq]
  decide

theorem ω₂_expand : B.ω₂ = B.α + B.β := by
  apply B.coord.injective
  rw [B.ω₂_eq,map_add,B.α_eq,B.β_eq]
  decide

theorem coordinates (x : F.P) :
    x+x = (2*(B.coord x).1) • B.α + ((B.coord x).1+(B.coord x).2) • B.β := by
  apply B.coord.injective
  rw [map_add,map_add,map_smul,map_smul,B.α_eq,B.β_eq]
  apply Prod.ext <;> simp <;> omega

private theorem α_value (k : ℤ)
    (h : (0,2) - k • ((1,-1) : ℤ × ℤ) ∈ signed)
    (g : (2,0) - (2+2+k) • ((1,-1) : ℤ × ℤ) ∈ signed) : k = -2 := by
  have h₈ : signed = {(1,-1),(0,2),(1,1),(2,0),(-1,1),(0,-2),(-1,-1),(-2,0)} := by decide
  simp [h₈,Prod.ext_iff] at h g
  omega

private theorem β_value (k : ℤ)
    (h : (1,-1) - k • ((0,2) : ℤ × ℤ) ∈ signed)
    (g : (1,1) - (k+2) • ((0,2) : ℤ × ℤ) ∈ signed) : k = -1 := by
  have h₈ : signed = {(1,-1),(0,2),(1,1),(2,0),(-1,1),(0,-2),(-1,-1),(-2,0)} := by decide
  simp [h₈,Prod.ext_iff] at h g
  omega

variable (h : d.RootSupport)
include h

theorem reflects {x y : F.P} (hx : x ∈ d.roots) (hy : y ∈ d.roots) :
    B.coord y - Lattice.pair y (d.coroot x) • B.coord x ∈ signed := by
  have hs := reflections_signed_mem h.signed (d.reflection_mem _ hx) ((d.mem_signedRoots _).mpr (.inl hy))
  rwa [B.signed_iff,reflection_apply,map_sub,map_smul] at hs

theorem βα : Lattice.pair B.β (d.coroot B.α) = -2 := by
  have hh := B.reflects h B.α_mem B.β_mem
  have hg := B.reflects h B.α_mem B.θ_mem
  rw [B.α_eq,B.β_eq] at hh
  rw [B.α_eq,B.θ_eq,B.θ_expand,add_pair,add_pair,(d.reflection _ B.α_mem).1] at hg
  exact α_value _ hh hg

theorem αβ : Lattice.pair B.α (d.coroot B.β) = -1 := by
  have hh := B.reflects h B.β_mem B.α_mem
  have hg := B.reflects h B.β_mem B.ω₂_mem
  rw [B.α_eq,B.β_eq] at hh
  rw [B.β_eq,B.ω₂_eq,B.ω₂_expand,add_pair,(d.reflection _ B.β_mem).1] at hg
  exact β_value _ hh hg

theorem pair_α (x : F.P) : Lattice.pair x (d.coroot B.α) = (B.coord x).1 - (B.coord x).2 := by
  have hc := congrArg (fun y => Lattice.pair y (d.coroot B.α)) (B.coordinates x)
  simp only [add_pair,smul_pair,(d.reflection _ B.α_mem).1,B.βα h] at hc
  omega

theorem pair_β (x : F.P) : Lattice.pair x (d.coroot B.β) = (B.coord x).2 := by
  have hc := congrArg (fun y => Lattice.pair y (d.coroot B.β)) (B.coordinates x)
  simp only [add_pair,smul_pair,(d.reflection _ B.β_mem).1,B.αβ h] at hc
  omega

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
