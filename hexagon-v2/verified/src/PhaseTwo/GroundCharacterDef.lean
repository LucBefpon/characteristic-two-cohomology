import PhaseTwo.GroundCharacterSpace
import PhaseTwo.GroundFiltrationForm

/-! # Integral characters of finite-dimensional subspaces over arbitrary fields -/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
variable {r : ℕ} (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction R) (P : Submodule K R)
open Bar.FiniteGroup GroundFiltration

theorem bounded (z : R ⊗[K] SplitMap.Laurent K r) :
    ∃ s : Finset (Lattice r), ∀ a ∉ s, Bar.FiniteGroup.slice (read K a) z = 0 := by
  classical
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun a ha => ?_⟩
    rw [map_add,hs a (fun h => ha (Finset.mem_union_left _ h)),
      ht a (fun h => ha (Finset.mem_union_right _ h)),zero_add]
  | tmul x p =>
    refine ⟨p.coeff.support,fun a ha => ?_⟩
    rw [slice_simple,show read K a p = 0 from Finsupp.notMem_support_iff.mp ha,zero_smul]

def projection (a : Lattice r) : R →ₗ[K] R :=
  (Bar.FiniteGroup.slice (read K a)).comp (X.alongHom σ).ρ.toLinearMap

theorem fixed (a : Lattice r) {x : R} (hx : x ∈ space σ X a) : projection σ X a x = x := by
  classical
  change Bar.FiniteGroup.slice (read K a) ((X.alongHom σ).ρ x) = _
  rw [show (X.alongHom σ).ρ x = x ⊗ₜ[K] AddMonoidAlgebra.single a (1:K) from hx,
    slice_simple,read_single,ite_eq_left rfl,one_smul]

theorem support (fin : Module.Finite K P) :
    (Function.support fun a : Lattice r => (Module.finrank K ↥(P ⊓ space σ X a) : ℤ)).Finite := by
  classical
  let b := Module.finBasis K P
  choose t ht using fun i => bounded ((X.alongHom σ).ρ (b i).val)
  let s := Finset.univ.biUnion t
  apply s.finite_toSet.subset
  intro a ha
  by_contra hn
  have hz (i : Fin (Module.finrank K P)) : projection σ X a (b i).val = 0 :=
    ht i a (fun hi => hn (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))
  have hv : (projection σ X a).comp P.subtype = 0 := b.ext hz
  have he : P ⊓ space σ X a = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    exact fun x hx => (fixed σ X a hx.2).symm.trans (LinearMap.congr_fun hv (⟨x,hx.1⟩ : P))
  apply ha
  dsimp only
  rw [he,Module.finrank_zero_of_subsingleton,Nat.cast_zero]

def characterOf (fin : Module.Finite K P) : AddMonoidAlgebra ℤ (Lattice r) :=
  .ofCoeff (Finsupp.ofSupportFinite _ (support σ X P fin))

theorem coeff (fin : Module.Finite K P) (a : Lattice r) :
    (characterOf σ X P fin).coeff a = (Module.finrank K ↥(P ⊓ space σ X a) : ℤ) := rfl

end
end PhaseTwo.GroundCharacter
