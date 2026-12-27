import PhaseTwo.NormalFieldNecessary

/-! # The intermediate test on literal subrings of the integral closure -/

noncomputable section
namespace PhaseTwo.NormalField
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.TheoremD
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K L B C U W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing U] [Algebra L U] [CommRing W] [Algebra L W]
    {f : B →+* U} {g : C →+* W} (hb : Scalar.Extends K L f) (hc : Scalar.Extends K L g)
    {i : B →ₐ[K] C} {j : U →ₐ[L] W}
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {X' : (G.extendField L).AlgebraAction U} {Y' : (G.extendField L).AlgebraAction W}

abbrev Norm (B : Type) [CommRing B] := ↥(integralClosure B (FractionRing B))

abbrev toNorm (K B : Type) [Field K] [CommRing B] [Algebra K B] :
    B →ₐ[K] Norm B := IsScalarTower.toAlgHom K B _

variable [IsDomain B]

omit [IsDomain B] in
theorem toNorm_injective : Function.Injective (toNorm K B) := by
  intro x y h
  exact IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val h)

theorem norm_fractions (z : Norm B) :
    ∃ a b : B, b ≠ 0 ∧ z * toNorm K B b = toNorm K B a := by
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors B) z.val
  exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp b.property,Subtype.ext h⟩

theorem literal_intermediate (k : C →ₐ[K] Norm B) (hk : Function.Injective k)
    (he : ∀ b, k (i b) = toNorm K B b) (hi : X.Equivariant Y i) :
    Rep.Intermediate X Y i := by
  refine ⟨hk.isDomain k,fun x y h => toNorm_injective (K := K) (by rw [← he,← he,h]),hi,?_,?_⟩
  · intro z
    obtain ⟨a,b,hb',hz⟩ := norm_fractions (K := K) (k z)
    exact ⟨a,b,hb',hk (by rw [map_mul,he,he,hz])⟩
  intro z
  let := i.toAlgebra
  let p : C →ₐ[B] FractionRing B := {
    (integralClosure B (FractionRing B)).val.toRingHom.comp k.toRingHom with
    commutes' := fun b => congrArg Subtype.val (he b) }
  exact (isIntegral_algHom_iff p (Subtype.val_injective.comp hk)).mp (k z).property

theorem subalgebra_test {Z : G.AlgebraAction (Norm B)}
    (hz : X.Equivariant Z (toNorm K B))
    {F : (G.extendField L).Flag} [CharP L 2] [IsAlgClosed L] (d : F.Data)
    (h : GoodSubalgebraAt d Z (toNorm K B)) : GoodIntermediateAt d X := by
  obtain ⟨S,hS,Y,hY,hg⟩ := h
  let k := (toNorm K B).codRestrict S fun b => hS ⟨b,rfl⟩
  refine ⟨S,inferInstance,inferInstance,Y,k,
    literal_intermediate S.val Subtype.val_injective (fun _ => rfl) ?_,hg⟩
  apply equivariant_action.mpr
  intro u b
  apply Subtype.ext
  exact (equivariant_action.mp hY u (k b)).symm.trans (equivariant_action.mp hz u b)

end PhaseTwo.NormalField
