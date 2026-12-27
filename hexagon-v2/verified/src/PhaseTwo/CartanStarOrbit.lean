import PhaseTwo.CartanStarLaw
import PhaseTwo.CartanStarLabel
import PhaseTwo.GaloisCommutantField

/-! # Galois orbits, stabilizers and fields via the integral star action -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
    {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
variable [CharP E 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

theorem based_move (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b)) (i : d.Λ) :
    based red F σ i.val = ((u.system red hs).move τ i).val := by
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment ((red.extendField E).extendField L)
    ((move G E σ).flag F) F
  rw [based_eq red F c]
  exact c.e.symm_apply_eq.mpr (star u red hs h c i).symm

theorem exists_star [Normal K L] (τ : E ≃ₐ[K] E) :
    ∃ σ : L ≃ₐ[K] L, (∀ b, σ (algebraMap E L b) = algebraMap E L (τ b)) ∧
    ∃ (g : ((G.extendField E).extendField L).Point L)
      (c : (Isomorphism.inner g).Alignment ((move G E σ).flag F) F),
        ∀ i : d.Λ, c.e ((u.system red hs).move τ i).val = i.val := by
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment ((red.extendField E).extendField L)
    ((move G E (τ.liftNormal L)).flag F) F
  exact ⟨τ.liftNormal L,τ.liftNormal_commutes L,g,c,star u red hs (τ.liftNormal_commutes L) c⟩

theorem based_lift [Normal K L] (τ : E ≃ₐ[K] E) (i : d.Λ) :
    based red F (τ.liftNormal L) i.val = ((u.system red hs).move τ i).val :=
  based_move u red hs (τ.liftNormal_commutes L) i

theorem stabilizer_iff [Normal K L] (τ : E ≃ₐ[K] E) (i : d.Λ) :
    τ ∈ (u.system red hs).stabilizer i ↔ based red F (τ.liftNormal L) i.val = i.val := by
  rw [based_lift u red hs,GaloisBlock.System.mem_stabilizer,Subtype.ext_iff]

variable [Normal K E]
theorem based_restrict (σ : L ≃ₐ[K] L) (i : d.Λ) :
    based red F σ i.val = ((u.system red hs).move (σ.restrictNormal E) i).val :=
  based_move u red hs (fun b => (σ.restrictNormal_commutes E b).symm) i

theorem restrict_stabilizer (σ : L ≃ₐ[K] L) (i : d.Λ) :
    σ.restrictNormal E ∈ (u.system red hs).stabilizer i ↔ based red F σ i.val = i.val := by
  rw [based_restrict u red hs σ,GaloisBlock.System.mem_stabilizer,Subtype.ext_iff]

variable [Normal K L]
theorem field_iff (i : d.Λ) (x : E) : x ∈ (u.system red hs).field i ↔
    ∀ σ : L ≃ₐ[K] L, based red F σ i.val = i.val →
      σ (algebraMap E L x) = algebraMap E L x := by
  rw [GaloisBlock.System.mem_field]
  constructor
  · intro h σ he
    have hm := (restrict_stabilizer u red hs σ i).mpr he
    rw [← σ.restrictNormal_commutes E, h _ ((u.system red hs).mem_stabilizer.mp hm)]
  intro h τ ht
  apply (algebraMap E L).injective
  rw [← τ.liftNormal_commutes L, h _ ((stabilizer_iff u red hs τ i).mp ht)]

variable [FiniteDimensional K E]
theorem orbit_iff (i j : d.Λ) :
    j ∈ (u.system red hs).orbit i ↔ ∃ σ : L ≃ₐ[K] L, based red F σ i.val = j.val := by
  rw [GaloisBlock.System.mem_orbit]
  constructor
  · rintro ⟨τ,rfl⟩
    exact ⟨_,based_lift u red hs τ i⟩
  rintro ⟨σ,h⟩
  exact ⟨σ.restrictNormal E,Subtype.ext ((based_restrict u red hs σ i).symm.trans h)⟩

theorem index_iff (i j : d.Λ) : (u.system red hs).index i = (u.system red hs).index j ↔
    ∃ σ : L ≃ₐ[K] L, based red F σ i.val = j.val := by
  rw [eq_comm,GaloisBlock.System.index_iff,orbit_iff u red hs]

end
end PhaseTwo.CartanStar
