import PhaseTwo.ManuscriptPolynomialLattice

/-!
# Recovering both factors from the product and the central characters
-/
namespace PhaseTwo.ManuscriptPolynomial
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi CharTwo.Extension.FaceData
open PhaseTwo.ManuscriptOrbit.Smooth PhaseTwo.ManuscriptLate.Blocks
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {d : F.Data} {r n : ℕ}

theorem lands_in (T : Subalgebra K R) (x y : G.Point R)
    (hx : ∀ a, x.eval a ∈ T) (hy : ∀ a, y.eval a ∈ T) (a : A) :
    (x * y⁻¹).eval a ∈ T := by
  let u : G.Point T := ⟨x.eval.codRestrict T hx⟩
  let v : G.Point T := ⟨y.eval.codRestrict T hy⟩
  have he : Point.extend T.val (u * v⁻¹) = x * y⁻¹ := by
    rw [map_mul,map_inv]
    rfl
  rw [← he]
  exact ((u * v⁻¹).eval a).property

theorem surjective_pull (h : Commutes ι κ) (hi : ι.ClosedImmersion)
    (hs : ∀ b, (sndHom L M).pull b ∈ (mult h).pull.range) :
    Function.Surjective (mult h).pull := by
  let T := (mult h).pull.range
  have hf (a) : (fstHom L M).pull a ∈ T := by
    obtain ⟨y,rfl⟩ := hi a
    let z := (prodGroup L M).generic
    have hz : (mult h).point z * (κ.point ((sndHom L M).point z))⁻¹ =
        ι.point ((fstHom L M).point z) := by rw [mult_point,mul_inv_cancel_right]
    have hx := lands_in T ((mult h).point z) (κ.point ((sndHom L M).point z))
      (fun a => ⟨a,rfl⟩) (fun a => hs (κ.pull a)) y
    rw [hz] at hx
    exact hx
  intro x
  change x ∈ T
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => exact T.add_mem ha hb
  | tmul a b =>
    have hp := T.mul_mem (hf a) (hs b)
    change (a ⊗ₜ[K] (1 : C)) * ((1 : B) ⊗ₜ[K] b) ∈ T at hp
    rwa [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hp

def iso_of_pull (i : L.Hom G) (h : Function.Bijective i.pull) : L.Isomorphism G := by
  let e := AlgEquiv.ofBijective i.pull h
  have hi : i.ClosedImmersion := h.2
  have he {S : Type} [CommRing S] [Algebra K S] (x : G.Point S) :
      i.point (⟨x.eval.comp e.symm.toAlgHom⟩ : L.Point S) = x :=
    Point.ext (AlgHom.ext fun a => congrArg x.eval (e.symm_apply_apply a))
  let j : G.Hom L :=
    { pull := e.symm.toAlgHom
      product := by
        intro S _ _ x y
        apply hi.injective
        rw [he,map_mul,he,he] }
  exact ⟨i,j,Hom.ext (AlgHom.ext fun b => e.apply_symm_apply b),
    Hom.ext (AlgHom.ext fun a => e.symm_apply_apply a)⟩

theorem iso_exists [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (h : Commutes ι κ) (hi : ι.ClosedImmersion)
    (hg : (ι.point (R := K)).range ⊔ (κ.point (R := K)).range = ⊤)
    (hs : ∀ b, (sndHom L M).pull b ∈ (mult h).pull.range) :
    Nonempty ((prodGroup L M).Isomorphism G) := by
  refine ⟨iso_of_pull (mult h) ⟨?_,surjective_pull h hi hs⟩⟩
  intro a b hab
  apply G.separating_of_smooth red.smooth
  intro y
  obtain ⟨x,rfl⟩ := mult_surjective h hg y
  exact congrArg x.eval hab

end
end PhaseTwo.ManuscriptPolynomial
