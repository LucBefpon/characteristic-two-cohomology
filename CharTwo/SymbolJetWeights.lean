import CharTwo.SymbolTorusAverage
import CharTwo.SymbolSubgroupSmooth
import CharTwo.SymbolBorelTransport
import CharTwo.SymbolFlag

/-!
# The torus projection of a subgroup jet

Pullback by the diagonal action at t conjugates the argument by the
inverse of t. A coefficient of degree i for the parameter of weight
a must therefore see only functions of character −i a.
-/
namespace CharTwo
open CharTwo.Lattice Symbol
noncomputable section
set_option autoImplicit false

namespace Lattice
variable {r : ℕ} (a : Lattice r)

def jetWeight (a : Lattice r) (i : ℕ) : Lattice r := (i : ℤ) • -a

theorem jetWeight_zero : jetWeight a 0 = 0 := by simp [jetWeight]
theorem jetWeight_one : jetWeight a 1 = -a := by simp [jetWeight]
theorem jetWeight_add (i j : ℕ) : jetWeight a (i+j) = jetWeight a i + jetWeight a j := by
  rw [jetWeight,Nat.cast_add,add_smul]
  rfl

end Lattice

namespace AffineGroup
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {F : G.Flag}
  {B : Subgroup (G.Point K)} {a : F.P} {n : ℕ} {q p : ℕ → A →ₗ[K] K}

def Flag.JetWeight (F : G.Flag) (a : F.P) (n : ℕ) (q : ℕ → A →ₗ[K] K) : Prop :=
  ∀ i, i < n → ∀ t b, q i (G.diagonal (F.T.τ t) b) = (character (jetWeight a i) t : K) * q i b

theorem Torus.Weight.first {v : G.lie} (hv : F.T.Weight a v) :
    F.JetWeight a 2 (SubgroupJet.firstSystem v) := by
  intro i hi t b
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [jetWeight_zero,character_zero,Units.val_one,one_mul]
    exact Hom.counit (conjugate (F.T.τ t)) b
  · have he := congrArg (fun x : G.lie => x.val.lin b) (hv t⁻¹)
    rw [localAd,map_inv,inv_inv,Hom.tangent_apply,character_inv] at he
    rw [jetWeight_one,character_neg]
    exact he

namespace Flag.Data
variable [Infinite K] (d : F.Data)

theorem diagonal_split : d.weights.Split G.diagonal :=
  d.sumLaw.restrict_split G.diagonal_biaction (bi_split d.regular_split d.unitLaws)

def projectJet (a : F.P) (p : ℕ → A →ₗ[K] K) (i : ℕ) : A →ₗ[K] K :=
  (p i).comp (d.diagonal_split.proj (jetWeight a i))

theorem projectJet_extract (a : F.P) (p : ℕ → A →ₗ[K] K) (i : ℕ) (b : A) :
    d.projectJet a p i b =
      Lattice.extract K (jetWeight a i) (fun t => p i (G.diagonal (F.T.τ t) b)) :=
  (d.extract_value d.diagonal_split _ _ _).symm

theorem projectJet_weight (a : F.P) (p : ℕ → A →ₗ[K] K) (n : ℕ) :
    F.JetWeight a n (d.projectJet a p) := by
  intro i _ t b
  rw [projectJet,LinearMap.comp_apply,d.diagonal_split.torus_proj ⟨t,rfl⟩,map_smul]
  change F.T.χ _ (F.T.τ t) * _ = _
  rw [F.T.χ_apply]
  rfl

theorem projectJet_eq (hq : F.JetWeight a n q) (hl : ∀ i, i < n → p i = q i)
    (i : ℕ) (hi : i < n) : d.projectJet a p i = q i := by
  apply LinearMap.ext
  intro b
  rw [d.projectJet_extract,hl i hi]
  simp only [hq i hi,extract_self]

theorem projectJet_vanishes (hb : F.T.τ.range ≤ B) (hp : SubgroupJet B n p)
    (a : F.P) (i : ℕ) (hi : i < n) (b : A) (h : b ∈ vanishIdeal (B : Set (G.Point K))) :
    d.projectJet a p i b = 0 := by
  rw [d.projectJet_extract]
  have he (t : TorusPoints K F.rank) : p i (G.diagonal (F.T.τ t) b) = 0 := by
    apply hp.vanishes _ hi
    intro g hg
    have ht := hb (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
    rw [G.diagonal_apply,← Hom.point_eval,conjugate_at]
    exact h _ (B.mul_mem (B.mul_mem (B.inv_mem ht) hg) ht)
  rw [show (fun t => p i (G.diagonal (F.T.τ t) b)) = 0 from funext he,map_zero]

end Flag.Data
end AffineGroup
end
end CharTwo
