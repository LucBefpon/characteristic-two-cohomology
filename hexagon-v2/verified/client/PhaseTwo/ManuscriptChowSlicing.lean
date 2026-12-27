import PhaseTwo.ManuscriptChowPowers

/-!
# Leading multiplicity under a residual decomposition
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

open scoped ENat
variable (S : Submonoid R) {I J : Ideal R}

def mass (I : Ideal R) : ℕ∞ :=
  Module.length (Localization S) (Localization S ⧸ I.map (algebraMap R (Localization S)))

theorem mass_top : mass S ⊤ = 0 := by
  apply Module.length_eq_zero_iff.mpr
  exact Ideal.Quotient.subsingleton_iff.mpr (Ideal.map_top _)

theorem mass_anti (h : I ≤ J) : mass S J ≤ mass S I := by
  let T := Localization S
  let f := Ideal.Quotient.factorₐ T (Ideal.map_mono (f := algebraMap R T) h)
  refine Module.length_le_of_surjective f.toLinearMap ?_
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ x,rfl⟩

theorem mass_split (I : Ideal R) (x : R) :
    mass S I = mass S (residual I x) + mass S (cut I x) := by
  let T := Localization S
  let f := algebraMap R T
  unfold mass
  rw [len_split (I.map f) (f x),loc_residual S T,cut,cut,Ideal.map_sup,
    Ideal.map_span,Set.image_singleton]

def thick (f : R) (I : Ideal R) (n : ℕ) := mass S (cut I (f^n))

theorem thick_split (I : Ideal R) (x f : R) (n : ℕ) :
    thick S f I n = mass S (residual (cut I (f^n)) x) + thick S f (cut I x) n := by
  unfold thick
  rw [mass_split S (cut I (f^n)) x,cut_order I (f^n) x]

theorem thick_add [IsNoetherianRing R] (I : Ideal R) (x f : R) {a b : ℤ}
    (h : Slope (thick S f (residual I x)) a) (g : Slope (thick S f (cut I x)) b) :
    Slope (thick S f I) (a+b) := by
  obtain ⟨m,hm⟩ := residual_cut_le I x f
  refine h.sum g (fun n => ?_) m (fun n => ?_)
  · rw [thick_split S I x f n]
    exact add_le_add_left (mass_anti S (cut_residual_le I x (f^n))) _
  rw [thick_split S I x f (n+m)]
  exact add_le_add (mass_anti S (hm n)) (mass_anti S (cut_pow_le (cut I x) f n (n+m) (Nat.le_add_right _ _)))

end
end PhaseTwo.ManuscriptChow
