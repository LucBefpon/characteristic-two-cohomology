import PhaseTwo.ManuscriptTableSpCartan
import PhaseTwo.ManuscriptTableGeneral

/-! # §9, triviality of opposition in the symplectic table -/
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

open CharTwo.Extension.FaceData

theorem α_ne_β : B.α ≠ B.β := by
  intro h
  have he := congrArg B.coord h
  rw [B.α_eq,B.β_eq] at he
  exact (by decide : ((1,-1) : ℤ × ℤ) ≠ (0,2)) he

include B in
theorem longest_neg (ho : d.Opposes) (hi : d.InvolutiveLongest) (x : F.P) :
    d.w₀ x = -x := by
  have hs (a : F.P) (ha : a ∈ simpleRoots d.roots) :
      -d.w₀ a = B.α ∨ -d.w₀ a = B.β := by
    have hh := (simpleRoots_opp_stable ho hi).2 a ha
    rwa [B.simple,Finset.mem_insert,Finset.mem_singleton] at hh
  have hβ : -d.w₀ B.β = B.β := by
    refine (hs _ B.simple_β).resolve_left ?_
    intro he
    obtain ⟨t,ht⟩ := B.β_double
    exact B.α_odd ⟨-d.w₀ t,by rw [← he,ht,map_add,neg_add]⟩
  have hα : -d.w₀ B.α = B.α := by
    refine (hs _ B.simple_α).resolve_right ?_
    intro he
    exact B.α_ne_β (d.w₀.injective (neg_injective (he.trans hβ.symm)))
  have ht : -d.w₀ (x+x) = x+x := by
    rw [B.coordinates x,map_add,map_smul,map_smul,neg_add,← smul_neg,← smul_neg,hα,hβ]
  rw [map_add,neg_add] at ht
  funext i
  have hz := congrFun ht i
  simp only [Pi.add_apply,Pi.neg_apply] at hz ⊢
  omega

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Extension.OrbitGeometry

include B in
theorem longest (red : G.Reductive) (x : F.P) : d.w₀ x = -x := by
  obtain ⟨h,_,E,⟨p⟩⟩ := reductive_root_hypotheses d red
  exact B.longest_neg (h.opposes E) p.involutive x

include B in
theorem r_eq (red : G.Reductive) : d.r = 2 := by
  rw [← (reductive_face_empty d red).2.2.2.1,count (B.longest red),Finset.sdiff_empty,
    B.simple,Finset.card_insert_of_notMem (by simpa using B.α_ne_β),Finset.card_singleton]

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
