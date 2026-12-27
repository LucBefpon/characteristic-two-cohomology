import PhaseTwo.ManuscriptTableSpCartan

/-! # §9, vanishing of the obstruction set for the symplectic table -/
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

/-- Divisibility by two distinguishes the long roots in C₂. -/
def bothEven (x : ℤ × ℤ) : Prop := x.1 % 2 = 0 ∧ x.2 % 2 = 0

instance (x : ℤ × ℤ) : Decidable (bothEven x) := by unfold bothEven; infer_instance

/-- Equal-parity root pairs with a root sum always have a root difference. -/
theorem difference : ∀ x ∈ signed, ∀ y ∈ signed, (bothEven x ↔ bothEven y) →
    x+y ∈ signed → x-y ∈ signed := by decide

namespace Based
variable (B : Based d)

theorem even_iff (x : F.P) : bothEven (B.coord x) ↔ ∃ y : F.P, x = y+y := by
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨B.coord.symm ((B.coord x).1 / 2,(B.coord x).2 / 2),B.coord.injective ?_⟩
    rw [map_add,LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · rw [Prod.fst_add]; change (B.coord x).1 = (B.coord x).1/2 + (B.coord x).1/2; omega
    rw [Prod.snd_add]; change (B.coord x).2 = (B.coord x).2/2 + (B.coord x).2/2; omega
  rintro ⟨y,rfl⟩
  rw [bothEven,map_add,Prod.fst_add,Prod.snd_add]
  omega

theorem even_preserved (w : F.P ≃ₗ[ℤ] F.P) (x : F.P) :
    bothEven (B.coord x) ↔ bothEven (B.coord (w x)) := by
  rw [B.even_iff,B.even_iff]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨w t,map_add _ _ _⟩
  rintro ⟨t,ht⟩
  exact ⟨w.symm t,w.injective (by rw [map_add,LinearEquiv.apply_symm_apply,ht])⟩

include B in
theorem omega_empty [Infinite K] (hw : WeylInvolution d w) : Omega d w = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hfix,x,hx,he,_,hd⟩ := (mem_Omega d).mp hu
  apply hd
  rw [B.signed_iff,map_sub]
  apply difference _ ((B.signed_iff _).mp hx) _ ((B.signed_iff _).mp (hw.signed_mem hx))
    (B.even_preserved w x)
  rw [← map_add,← he,← B.signed_iff]
  exact (Finset.mem_filter.mp hfix).1

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
