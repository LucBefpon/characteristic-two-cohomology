import PhaseTwo.DerivedCoverFinite
import PhaseTwo.ResidualReductive

/-!
# Connectedness from the absence of finite quotients
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

def NoFiniteImage (X : Type) [Group X] : Prop :=
  ∀ (Y : Type) [Group Y] [Finite Y] (φ : X →* Y) (x : X), φ x = 1

variable {X : Type} [Group X]

theorem NoFiniteImage.neutral [Algebra.FiniteType K A] (hn : NoFiniteImage X)
    (φ : X →* G.Point K) (x : X) : φ x ∈ neutral (⊤ : Subgroup (G.Point K)) := by
  let H := AffineGroup.neutral (⊤ : Subgroup (G.Point K))
  obtain ⟨n,g,_,h⟩ := closed_finite_cosets (H := (⊤ : Subgroup (G.Point K)))
    (fun _ he => (he (Subgroup.mem_top _)).elim)
  let q : G.Point K → G.Point K ⧸ H := QuotientGroup.mk
  have hs : Function.Surjective (q ∘ g) := by
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨j,b,hb,rfl⟩ := h a (Subgroup.mem_top _)
    exact ⟨j,(QuotientGroup.mk_mul_of_mem (g j) hb).symm⟩
  let := Finite.of_surjective _ hs
  let π := (MulAction.toPermHom (G.Point K) (G.Point K ⧸ H)).comp φ
  have he : q (φ x * 1) = q 1 :=
    congrArg (fun σ : Equiv.Perm (G.Point K ⧸ H) => σ (q 1)) (hn _ π x)
  rw [mul_one] at he
  have hy := (QuotientGroup.eq (s := H) (a := 1) (b := φ x)).mp he.symm
  rwa [inv_one,one_mul] at hy

namespace Realization
open CharTwo.Vertex.Family
variable (D : Realization G I X) [Finite I] [Algebra.FiniteType K A]

theorem domain (hn : NoFiniteImage X) : IsDomain D.ring := by
  let := D.finiteType
  let H := neutral (⊤ : Subgroup (D.group.Point K))
  let := Hull.domain H (neutral_connected _)
  refine Function.Injective.isDomain (Hull.π H) ?_
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply eval_ext
  intro x
  rw [map_zero]
  exact (Hull.zero_iff H a).mp ha _ (hn.neutral D.point x)

omit [Finite I] [Algebra.FiniteType K A] in
theorem point_surjective (hπ : Function.Surjective D.π) :
    Function.Surjective (D.morph.point (R := K)) := by
  intro g
  obtain ⟨x,rfl⟩ := hπ g
  exact ⟨D.point x,rfl⟩

variable [CharP K 2] [IsAlgClosed K]

omit [Finite I] in
theorem injective (red : G.Reductive) (hπ : Function.Surjective D.π) :
    Function.Injective D.morph.pull := by
  intro a b h
  apply G.separating_of_smooth red.smooth
  intro g
  obtain ⟨x,rfl⟩ := hπ g
  exact congrArg (eval D.ring x) h

end Realization
end
end PhaseTwo.DerivedCover

