import PhaseTwo.ManuscriptPicardShift
import PhaseTwo.ManuscriptPicardFrame
import PhaseTwo.ManuscriptPicardDelta

/-!
# The torus transformation law of the determinant
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Cartier Module
open _root_.PhaseTwo.OrbitFieldGradedLocal

namespace Toral
open _root_.PhaseTwo.ManuscriptPicard.Label
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

open scoped Matrix

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem scale_columns {ι : Type} [Fintype ι] (U : ι → R →ₗ[K] A) (g h : A →ₐ[K] B)
    (u : ι → B) (he : ∀ i r, g (U i r) = u i * h (U i r)) (s : ι → R) :
    g (volume U s) = (∏ i, u i) * h (volume U s) := by
  rw [volume,AlgHom.map_det,AlgHom.map_det,← Matrix.det_diagonal,mul_comm,← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal,mul_comm]
  exact he j (s i)

variable (m : Mark red redY π x y F w)

def scalar (t : Fin F.rank → Bˣ) : Index m → B :=
  Sum.elim (fun i => (ringCharacter i.val t : B)) (fun _ => 1)

omit [Algebra K B] in
theorem scalar_prod (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val)
    {ρ : F.P} (hρ : (2 : ℤ) • ρ = ∑ b ∈ m.data.roots, b) (t : Fin F.rank → Bˣ) :
    (∏ i, scalar m t i) = (ringCharacter (ρ - w ρ) t : B) := by
  rw [Fintype.prod_sum_type]
  change (∏ i : Positive m.data w, (ringCharacter i.val t : B)) *
      (∏ _ : axes m.data (morphism red π x), (1 : B)) = _
  rw [Finset.prod_const_one,mul_one,product]
  have hs : (∑ i : Positive m.data w, i.val) = ∑ b ∈ moved m.data w, b :=
    (Finset.sum_attach (moved m.data w) (fun i => i))
  rw [hs,delta redY hn (expPoint redY y).property ho hρ]

def Stabilizes (red : G.Reductive) (x : Null G) (π : Y.Hom G) (h : Y.Point B) : Prop :=
  π.point h * base B (expPoint red x).val = base B (expPoint red x).val * π.point h

theorem fixed_under (m : Mark red redY π x y F w) (h : Y.Point B)
    (h₀ : Stabilizes red x π h) (r : orbit_normal red x) :
    morphism red π x r ∈ fixedBy h := by
  obtain ⟨d,rfl⟩ := (fiber_test red π x h).mpr h₀
  exact fun g => ((fixed_iff red m.isogeny x _).mpr ⟨r,rfl⟩) B g d

theorem column (q : m.data.RootGroups) (t : Fin F.rank → Bˣ)
    (ht : Stabilizes red x π (F.T.splitMap.hom B t)) (g : Y.Point K)
    (i : Index m) (r : orbit_normal red x) :
    (base B g * F.T.splitMap.hom B t).eval (fields m q i r) =
      scalar m t i * algebraMap K B (g.eval (fields m q i r)) := by
  have hr := fixed_under m _ ht r
  cases i with
  | inl j =>
    exact field_weight (Y.separating_of_smooth redY.smooth) m.data hr (plus_weight q j) g
  | inr j =>
    rw [show scalar m t (.inr j) = 1 from rfl,one_mul]
    exact scale_fixed m.data _ hr (base B g)

theorem transform (q : m.data.RootGroups) (hn : F.Implements (expPoint redY y).val w.toLinearMap)
    (ho : OpenAt F (expPoint redY y).val) {ρ : F.P}
    (hρ : (2 : ℤ) • ρ = ∑ b ∈ m.data.roots, b) (t : Fin F.rank → Bˣ)
    (ht : Stabilizes red x π (F.T.splitMap.hom B t)) (g : Y.Point K)
    (s : Index m → orbit_normal red x) :
    (base B g * F.T.splitMap.hom B t).eval (volume (fields m q) s) =
      (ringCharacter (ρ - w ρ) t : B) * algebraMap K B (g.eval (volume (fields m q) s)) := by
  rw [← scalar_prod m hn ho hρ]
  exact scale_columns (fields m q) _ (base B g).eval (scalar m t) (column m q t ht g) s

end Toral
end PhaseTwo.ManuscriptPicard
