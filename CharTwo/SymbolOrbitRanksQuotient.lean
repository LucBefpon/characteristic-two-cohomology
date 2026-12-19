import CharTwo.SymbolOrbitRanksImage

/-! # The reduced longest-element image modulo twice the self-dual lattice -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
set_option autoImplicit false
open Matrix
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} (d : F.Data)
open OrbitLattice

def orbitReduction : d.orbitImage →ₗ[ℤ] LinearMap.range (d.orbitOpp (ZMod 2)) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => ⟨reduce x.val.val, by
      obtain ⟨a,ha⟩ := (d.mem_orbitImage x.val).mp x.property
      exact ⟨reduce a,(d.orbitOpp_cast _ a).trans (congrArg reduce ha)⟩⟩
    map_zero' := Subtype.ext (map_zero (reduceLinear (Fin F.rank)))
    map_add' := fun x y => Subtype.ext (map_add (reduceLinear _) x.val.val y.val.val)
  }

theorem orbitReduction_apply (x : d.orbitImage) :
    (d.orbitReduction x).val = reduce x.val.val := rfl

theorem orbitReduction_surjective (hw : d.InvolutiveLongest) :
    Function.Surjective d.orbitReduction := by
  rintro ⟨_,y,rfl⟩
  obtain ⟨a,rfl⟩ := reduce_surjective y
  exact ⟨⟨⟨_,hw.image a⟩,⟨a,rfl⟩⟩,Subtype.ext (d.orbitOpp_cast _ a).symm⟩

theorem orbitReduction_ker :
    LinearMap.ker d.orbitReduction = (doubles d.Γ).comap d.orbitImage.subtype := by
  ext x
  rw [LinearMap.mem_ker,Subtype.ext_iff,d.orbitReduction_apply]
  exact d.gamma_reduction x.val

/-- Reduction identifies (1 − w₀)P / 2Γ with the image of 1 − w₀ on P/2P. -/
def orbitReductionEquiv (hw : d.InvolutiveLongest) :
    (d.orbitImage ⧸ (doubles d.Γ).comap d.orbitImage.subtype) ≃ₗ[ℤ]
      LinearMap.range (d.orbitOpp (ZMod 2)) :=
  (Submodule.quotEquivOfEq _ _ d.orbitReduction_ker.symm).trans
    (d.orbitReduction.quotKerEquivOfSurjective (d.orbitReduction_surjective hw))

theorem orbitReductionEquiv_mk (hw : d.InvolutiveLongest) (x : d.orbitImage) :
    (d.orbitReductionEquiv hw (Submodule.Quotient.mk x)).val = reduce x.val.val := rfl

theorem orbit_reduced_index (hw : d.InvolutiveLongest) :
    Nat.card (d.orbitImage ⧸ (doubles d.Γ).comap d.orbitImage.subtype) = 2 ^ d.t₀ := by
  let := Fintype.ofFinite (LinearMap.range (d.orbitOpp (ZMod 2)))
  rw [Nat.card_congr (d.orbitReductionEquiv hw).toEquiv,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  rfl

theorem orbit_index_mul (hw : d.InvolutiveLongest) :
    2 ^ d.t₀ * Nat.card (d.Γ ⧸ d.orbitImage) = 2 ^ d.r := by
  rw [← d.orbit_reduced_index hw,index_mul _ _ _ d.doubles_le_orbitImage,doubles_index]
  rfl

end CharTwo.AffineGroup.Flag.Data
