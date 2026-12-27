import PhaseTwo.NormalOrbitDegree
import PhaseTwo.NormalOrbitStar
import PhaseTwo.CartanStarFixed

/-! # The commutant as the field of the geometric highest weight -/

namespace PhaseTwo.NormalOrbit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Isotypic HeightKernel GaloisLayer
open IsotypicStar (rise)
variable {K E L A M N : Type} [Field K] [Field E] [Algebra K E]
    [Field L] [CharP L 2] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [IsAlgClosed L]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module E N]
    {H : AffineGroup K A} {V : H.Representation M}
    {W : (H.extendField E).Representation N}
    {F : ((H.extendField E).extendField L).Flag} {d : F.Data}
    {ρ : (splitTorus E F.rank).Hom (H.extendField E)}
    {m : ℤ} {s : Split d W m} {P Q : Submodule K M}
    {a : Decomposition V P Q} (redH : H.Reductive) (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t)
    (g : Grouped (identity (H.extendField E)) s a)


variable (u : a.I) (i : g.Fibre u)
include redH hs

theorem stabilizer_iff {σ : L ≃ₐ[K] L} {τ : E ≃ₐ[K] E}
    (h : ∀ b, σ (algebraMap E L b) = algebraMap E L (τ b)) :
    τ ∈ g.stabilizer u i ↔
      CartanStar.based redH F σ i.val.val.val = i.val.val.val := by
  rw [g.mem_stabilizer,Subtype.ext_iff,Subtype.ext_iff,Subtype.ext_iff,
    ← star redH hs g h i.val]
  rfl

theorem field_iff [Normal K E] [Normal K L] (x : E) :
    x ∈ g.field u i ↔ ∀ σ : L ≃ₐ[K] L,
      CartanStar.based redH F σ i.val.val.val = i.val.val.val →
        σ (algebraMap E L x) = algebraMap E L x := by
  rw [g.mem_field]
  constructor
  · intro h σ he
    have hm := (stabilizer_iff redH hs g u i
      (fun b => (σ.restrictNormal_commutes E b).symm)).mpr he
    rw [← σ.restrictNormal_commutes E, h _ ((g.mem_stabilizer u).mp hm)]
  intro h τ ht
  apply (algebraMap E L).injective
  rw [← τ.liftNormal_commutes L,h _ ((stabilizer_iff redH hs g u i
    (τ.liftNormal_commutes L)).mp ht)]

theorem embedded_field [IsGalois K E] [Normal K L] (x : L) :
    x ∈ (g.field u i).map (IsScalarTower.toAlgHom K E L) ↔
      IsSeparable K x ∧ ∀ σ : L ≃ₐ[K] L,
        CartanStar.based redH F σ i.val.val.val = i.val.val.val → σ x = x := by
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨IsSeparable.map (IsScalarTower.toAlgHom K E L) (RingHom.injective _)
      (IsGalois.separable K y), (field_iff redH hs g u i y).mp hy⟩
  rintro ⟨hx,hg⟩
  let _ := Normal.tower_top_of_normal K E L
  have hfix (γ : L ≃ₐ[E] L) : γ x = x := by
    apply hg (γ.restrictScalars K)
    have hγ : ∀ b, γ.restrictScalars K (algebraMap E L b) = algebraMap E L ((1:E ≃ₐ[K] E) b) :=
      fun b => γ.commutes b
    exact (stabilizer_iff redH hs g u i hγ).mp (g.stabilizer u i).one_mem
  obtain ⟨y,hy⟩ := CartanStar.separable_fixed (IsSeparable.tower_top E hx) hfix
  refine ⟨y,(field_iff redH hs g u i y).mpr ?_,hy⟩
  rw [hy]
  exact hg

end
end PhaseTwo.NormalOrbit
