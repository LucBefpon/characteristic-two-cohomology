import PhaseTwo.ToralLaurent

/-! # The interchange torus generates the entire extension -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K]
  [CommRing A] [Algebra K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Rigidity PhaseTwo.Residual
variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {hs : Function.Surjective π} 
open CharTwo.OrbitLattice Module
variable {B : Type} [CommRing B] [Algebra K B] {s' : ℕ}
  {ρ : F.P →ₗ[ℤ] CharTwo.Lattice s'}
variable {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T] {r : ℕ}
open CharTwo.Degree
variable {N : AffineGroup K B} {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N}
  {c : CocharacterForm F w π ρ}
  {C ι : Type} [CommRing C] [Algebra K C]
open PhaseTwo.Residual.OpenProduct



theorem word_units (t : Fin r → Tˣ) (a : Fin r)
    (L : Subalgebra K T) (h : ∀ y, (word t y).val ∈ L) : (t a).val ∈ L ∧ (t a)⁻¹.val ∈ L := by
  constructor
  · simpa only [word_single] using h (unitVector a)
  simpa only [word_neg,word_single] using h (-unitVector a)

def liftUnits (t : Fin r → Tˣ) (L : Subalgebra K T)
    (h : ∀ y, (word t y).val ∈ L) (i : Fin r) : Lˣ where
  val := ⟨_,(word_units t i L h).1⟩
  inv := ⟨_,(word_units t i L h).2⟩
  val_inv := Subtype.ext (t i).val_inv
  inv_val := Subtype.ext (t i).inv_val

variable [Infinite K] [CharP K 2] (d' : FactorUnits c (fixed θ) S) (sep : N.separating)
    (z : TorusPosition F w π U S θ) (f : Factors (fixed θ) S θ)
include d' sep z f

theorem base_recovery (a : Fin (a_w w) → Tˣ) (b : Fin (s-a_w w) → Tˣ)
    (m : (Hull.scheme (fixed θ)).Point T) (L : Subalgebra K T)
    (ha : ∀ y, (word a y).val ∈ L) (hg : ∀ g, (c.factor U θ a b m).eval g ∈ L) :
    ∀ g, m.eval g ∈ L := by
  let h := d'.adjust sep z f a m
  have hm : ∀ g, h.eval g ∈ L := by
    intro g
    have he := hg (d'.core sep z f g)
    rw [d'.factor_direct sep z f] at he
    have hk := (d'.direct_recover sep z f (a^2) b h).2.2
    rw [← DFunLike.congr_fun hk g]
    exact he
  let x : (Hull.scheme (fixed θ)).Point L := ⟨h.eval.codRestrict _ hm⟩
  let y := liftUnits a L ha
  have hy : (fun i => Units.map L.val.toRingHom.toMonoidHom (y⁻¹ i)) = a⁻¹ := by
    funext i
    rw [Pi.inv_apply,map_inv]
    rfl
  have he : Point.extend L.val (d'.adjust sep z f y⁻¹ x) = m := by
    rw [d'.adjust_natural sep z f,hy,show Point.extend L.val x = h from rfl]
    exact d'.adjust_inverse sep z f a m
  intro g
  rw [← he]
  exact ((d'.adjust sep z f y⁻¹ x).eval g).property

theorem substitution_generates (e : Hull.Coord (fixed θ) →ₐ[K] C) (he : Function.Surjective e)
    (ι : Type) : Generates (c.substitution U θ e ι).range (ta K ι (a_w w) (s-a_w w) C) := by
  intro L hL h
  refine OpenProduct.generated L ?_ (fun i => hL ⟨MvPolynomial.X i,c.substitution_X U θ e ι i⟩)
    (fun i => word_units _ i _ h) (fun i => ?_)
  · intro x
    obtain ⟨g,rfl⟩ := he x
    exact base_recovery d' sep z f _ (tb K ι _ _ C) ⟨(OpenProduct.base K ι _ _ C).comp e⟩
      L h (fun y => hL ⟨MvPolynomial.C y,c.substitution_C U θ e ι y⟩) g
  have ht := d'.substitution_tb sep z e ι i
  exact ⟨hL ht.1,hL ht.2⟩

end
end PhaseTwo.Toral
