import CharTwo.CascadeBasis
import CharTwo.SymbolFlag

/-! # The rank and the reduced torus annihilator, for all central forms -/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem Representative.involutive [Infinite K] (w : d.Representative) : d.InvolutiveLongest :=
  fun a => w.involution a

variable (d)

def cascadeCoordinates : d.Γ →ₗ[ℤ] (↥d.cascade → ℤ) where
  toFun a i := Lattice.pair a.val (d.coroot i.val)
  map_add' _ _ := funext fun _ => add_pair _ _ _
  map_smul' _ _ := funext fun _ => smul_pair _ _ _

variable {d}
namespace Expansion
variable (e : d.Expansion) (hw : d.InvolutiveLongest)

def cascadeSum (e : d.Expansion) (hw : d.InvolutiveLongest) : (↥d.cascade → ℤ) →ₗ[ℤ] d.Γ where
  toFun f := ⟨∑ i : d.cascade, f i • i.val,
    d.Γ.sum_mem fun i _ => d.Γ.smul_mem _ (e.root_gamma hw i.val i.property)⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,Submodule.coe_add]
  map_smul' c f := by
    apply Subtype.ext
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Submodule.coe_smul,
      RingHom.id_apply,Finset.smul_sum]

include e in
theorem cascadeCoordinates_injective : Function.Injective d.cascadeCoordinates :=
  fun a b h => Subtype.ext (e.ext a.property b.property
    fun x hx => congrFun h ⟨x,hx⟩)

theorem pairing_sum (f : ↥d.cascade → ℤ) (j : d.cascade) :
    d.cascadeCoordinates (e.cascadeSum hw f) j = f j * 2 := by
  change Lattice.pair (∑ i : d.cascade, f i • i.val) (d.coroot j.val) = _
  rw [sum_pair,Finset.sum_eq_single j]
  · rw [smul_pair, (d.reflection _ (d.recursion.subset j.property)).1]
  · intro i _ h
    rw [smul_pair,e.orthogonal hw i.property j.property (fun he => h (Subtype.ext he)),mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem cascadeSum_injective : Function.Injective (e.cascadeSum hw) := by
  intro f g he
  funext j
  have h := congrArg (fun u => d.cascadeCoordinates u j) he
  rw [e.pairing_sum hw,e.pairing_sum hw] at h
  omega

include e hw in
theorem rank : d.cascade.card = d.r := by
  have hle := LinearMap.finrank_le_finrank_of_injective (e.cascadeSum_injective hw)
  have hge := LinearMap.finrank_le_finrank_of_injective e.cascadeCoordinates_injective
  rw [Module.finrank_pi,Fintype.card_coe] at hle hge
  exact le_antisymm hle hge

include e hw in
theorem annihilator [CharP K 2] (t : TorusPoints K F.rank) :
    (∀ a ∈ d.Γ, character a t = 1) ↔ ∀ a ∈ d.cascade, character a t = 1 := by
  refine ⟨fun h a ha => h a (e.root_gamma hw a ha),fun h a ha => ?_⟩
  have hs : character (a+a) t = 1 := by
    rw [e.twice ha]
    generalize d.cascade = S at h ⊢
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty,character_zero]
    | insert b S hn ih =>
      rw [Finset.sum_insert hn,character_add,character_smul,h b (Finset.mem_insert_self _ _),
        one_zpow,one_mul]
      exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
  rw [character_add,← sq] at hs
  apply Units.ext
  apply frobenius_inj K 2
  change (character a t : K) ^ 2 = (↑(1 : Kˣ) : K) ^ 2
  rw [← Units.val_pow_eq_pow_val,hs,Units.val_one,one_pow]

end Expansion
end
end CharTwo.AffineGroup.Flag.Data
