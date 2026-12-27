import SpringerAlternation
import SpringerSheafClasses

/-!
# The release canonical module is the double dual of top forms

First use the ordered family as given. Then reindex to Fin n to see
that the class is independent of the indexing type. Finally identify
the unique sheaf class realizing the double dual by global sections.
-/
noncomputable section
namespace SpringerDifferentials
open PhaseTwo.ManuscriptPicard SpringerAffine
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

variable (K ι R : Type) [Field K] [CommRing R] [Algebra K R] [Fintype ι]

def formsDual : Module.Dual R (SpringerExterior.Exterior R ι (Ω K R)) ≃ₗ[R] poly K ι R :=
  (SpringerExterior.dual R ι (Ω K R)).trans
    (LinearEquiv.ofBijective (restrict K ι R) (restrict_bijective K ι R))

theorem formsDual_eval (f : Module.Dual R (SpringerExterior.Exterior R ι (Ω K R))) (x : ι → R) :
    (formsDual K ι R f).val x = f (SpringerExterior.wedge R ι (Ω K R) (d K R ∘ x)) := rfl

def canonicalEquiv : canonical K ι R ≃ₗ[R]
    Module.Dual R (Module.Dual R (SpringerExterior.Exterior R ι (Ω K R))) :=
  (formsDual K ι R).dualMap

abbrev doubleDual (K R : Type) [Field K] [CommRing R] [Algebra K R] (n : ℕ) :=
  Module.Dual R (Module.Dual R (SpringerExterior.Exterior R (Fin n) (Ω K R)))

def indexed : canonical K ι R ≃ₗ[R] doubleDual K R (Fintype.card ι) :=
  ((SpringerExterior.dual R (Fin (Fintype.card ι)) (Ω K R)).trans
    ((AlternatingMap.domDomCongrₗ R (Fintype.equivFin ι).symm).trans
      (LinearEquiv.ofBijective (restrict K ι R) (restrict_bijective K ι R)))).dualMap

variable {K ι R} [IsDomain R] {n : ℕ}

def Represents (K : Type) [Field K] [Algebra K R] (n : ℕ) (c : SheafClasses R) : Prop :=
  ∃ L : LineSheaf R, sheafClass L = c ∧ Nonempty (doubleDual K R n ≃ₗ[R] LineSheaf.Γ L)

theorem unique {c c' : SheafClasses R} (h : Represents K n c) (h' : Represents K n c') :
    c = c' := by
  obtain ⟨L,rfl,⟨e⟩⟩ := h
  obtain ⟨M,rfl,⟨f⟩⟩ := h'
  exact sheafClass_iff.mpr ⟨(LineSheaf.lift_iso (e.symm.trans f)).choose⟩

theorem realizes {L : LineSheaf R} (e : canonical K ι R ≃ₗ[R] LineSheaf.Γ L) :
    Represents K (Fintype.card ι) (sheafClass L) :=
  ⟨L,rfl,⟨(indexed K ι R).symm.trans e⟩⟩

#print axioms formsDual_eval
#print axioms canonicalEquiv
#print axioms indexed
#print axioms unique
#print axioms realizes
end SpringerDifferentials
