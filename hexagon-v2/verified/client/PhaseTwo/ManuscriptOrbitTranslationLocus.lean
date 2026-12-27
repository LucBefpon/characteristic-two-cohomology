import PhaseTwo.ManuscriptOrbitTranslationPresent
import PhaseTwo.ManuscriptOrbitTranslationNil
import PhaseTwo.SpanGroupImage

/-!
# Test points of the reduced orbit closure

We use the kernel of the ordinary orbit comorphism. Its equations
are exactly the vanishing equations on geometric conjugates. All
its points are involutions, including on nonreduced test algebras.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Span

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y} {t : Y.Point R}

def OnClosure (redY : Y.Reductive) (y : Null Y) (t : Y.Point R) : Prop :=
  ∀ a, fromOrbit redY y a = 0 → t.eval a = 0

theorem OnClosure.iff :
    OnClosure redY y t ↔ ∃ p : ordinary redY y →ₐ[K] R,
      value Y (fromOrbit redY y).rangeRestrict p = t := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := factors h
    exact ⟨p,Point.ext hp⟩
  rintro ⟨p,rfl⟩ a ha
  change p ((fromOrbit redY y).rangeRestrict a) = 0
  rw [show (fromOrbit redY y).rangeRestrict a = 0 from Subtype.ext ha,map_zero]

theorem OnClosure.one (redY : Y.Reductive) (y : Null Y) :
    OnClosure redY y (1 : Y.Point R) := by
  intro a ha
  have hu : (fromOrbit redY y).rangeRestrict a = 0 := Subtype.ext ha
  rw [Point.one_eval,← origin_eval redY y a,hu,map_zero,map_zero]

theorem OnClosure.square (h : OnClosure redY y t) : t^2 = 1 := by
  have hk : ∀ a, Inversion.restrict Y.σ a = 0 → t.eval a = 0 := by
    intro a ha
    exact h a ((congrArg (groupPull redY y) ha).trans (map_zero _))
  let v : Y.Involutions →ₐ[K] R :=
    Ideal.Quotient.liftₐ _ t.eval (fun a ha => hk a (Ideal.Quotient.eq_zero_iff_mem.mpr ha))
  have he : Point.extend v Y.universalI = t := Point.ext rfl
  rw [← he,← map_pow,Y.universalI_sq,map_one]

theorem OnClosure.conjugate (redY : Y.Reductive) (y : Null Y) (g : Y.Point R) :
    OnClosure redY y (conjugated (expPoint redY y).val g) := by
  intro a ha
  rw [← fromOrbit_eval,ha,map_zero]

theorem OnClosure.open_point (hc : IsConj (expPoint redY y).val n) :
    OnClosure redY y (base R n) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  rw [base_mul,base_mul,base_inv]
  exact OnClosure.conjugate redY y (base R g)

theorem closure_ideal (redY : Y.Reductive) (y : Null Y) (a : A) :
    fromOrbit redY y a = 0 ↔
      ∀ t ∈ Set.range (fun g => g*(expPoint redY y).val*g⁻¹), t.eval a = 0 := by
  constructor
  · rintro ha _ ⟨g,rfl⟩
    exact OnClosure.conjugate redY y g a ha
  intro ha
  apply Y.separating_of_smooth redY.smooth
  intro g
  rw [fromOrbit_eval,map_zero]
  exact ha _ ⟨g,rfl⟩

theorem commutator_of_closure (hc : IsConj (expPoint redY y).val n)
    (ht : OnClosure redY y (t * base R n)) :
    ∀ a : A, (∀ z ∈ commutatorSet n, z.eval a = 0) → t.eval a = 0 := by
  intro a ha
  let b := (Y.generic * (base A n)⁻¹).eval a
  have hb {S : Type} [CommRing S] [Algebra K S] (u : Y.Point S) :
      u.eval b = (u * (base S n)⁻¹).eval a := by
    change (Point.extend u.eval (Y.generic * (base A n)⁻¹)).eval a = _
    rw [map_mul,map_inv,extend_base,extend_generic]
  have h : fromOrbit redY y b = 0 := by
    apply (closure_ideal _ _ _).mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨v,hv⟩ := isConj_iff.mp hc.symm
    change (g * (expPoint redY y).val * g⁻¹).eval b = 0
    rw [hb,← hv]
    exact ha _ ⟨g*v,by change _ = g*(v*n*v⁻¹)*g⁻¹*n⁻¹; group⟩
  have he := ht b h
  rwa [hb,mul_inv_cancel_right] at he

end PhaseTwo.ManuscriptOrbit.Translation
