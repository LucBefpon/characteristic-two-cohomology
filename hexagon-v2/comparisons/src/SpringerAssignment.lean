import SpringerSheafClasses
import SpringerEigenmodules

/-!
# Intrinsic characterization of the character assignment

Realization here concerns the actual module of global sections and
an explicitly specified set of functions in the total space. All
linearity and image conditions use the given pullback map.
-/
noncomputable section
namespace SpringerAssignment
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Grading
open _root_.PhaseTwo.ManuscriptPicard.Lines
open SpringerAffine SpringerAffine.LineSheaf SpringerEigenmodules
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 140000

variable {R A M C : Type} [CommRing R] [IsDomain R] [CommRing A] [CommGroup M] [CommGroup C]

def Realized (f : R →+* A) (P : A → Prop) (X : LineSheaf R) : Prop :=
  ∃ u : Γ X → A, Function.Injective u ∧
    (∀ s t, u (s+t) = u s + u t) ∧ (∀ (r : R) s, u (r • s) = f r * u s) ∧
    ∀ a, (∃ s, u s = a) ↔ P a

theorem realized_iff [Algebra R A] (E : Grading (algebraMap R A) M)
    (X : LineSheaf R) (c : M) {P : A → Prop} (hp : ∀ z, E.eig c z ↔ P z) :
    Nonempty (Γ X ≃ₗ[R] eigenspace E c) ↔ Realized (algebraMap R A) P X := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun s => (e s).val,fun _ _ h => e.injective (Subtype.ext h),?_,?_,?_⟩
    · exact fun s t => congrArg Subtype.val (map_add e s t)
    · intro r s
      change (e (r • s)).val = algebraMap R A r * (e s).val
      rw [map_smul,Submodule.coe_smul_of_tower,Algebra.smul_def]
    intro a
    rw [←hp]
    constructor
    · rintro ⟨s,rfl⟩
      exact (e s).property
    intro ha
    obtain ⟨s,hs⟩ := e.surjective ⟨a,ha⟩
    exact ⟨s,congrArg Subtype.val hs⟩
  rintro ⟨u,hi,ha,hs,hr⟩
  let v : Γ X →ₗ[R] eigenspace E c :=
    { toFun s := ⟨u s,(hp _).mpr ((hr _).mp ⟨s,rfl⟩)⟩
      map_add' s t := Subtype.ext (ha s t)
      map_smul' r s := Subtype.ext ((hs r s).trans (Algebra.smul_def _ _).symm) }
  refine ⟨LinearEquiv.ofBijective v ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩⟩
  intro a
  obtain ⟨s,hs⟩ := (hr a.val).mpr ((hp _).mp a.property)
  exact ⟨s,Subtype.ext hs⟩

theorem assignment {f : R →+* A} (E : Grading f M)
    (φ : ClassGroup R ≃* M) (hφ : ∀ x c, φ x = c ↔ E.Classifies x c)
    (η : M ≃* C) (P : C → A → Prop) (hP : ∀ c a, E.eig c a ↔ P (η c) a) :
    ∃! e : SheafClasses R ≃* C,
      ∀ (X : LineSheaf R) (χ : C), e (sheafClass X) = χ ↔ Realized f (P χ) X := by
  let := f.toAlgebra
  let ψ := (((globalSections R).trans (picClass R)).trans φ).trans η
  apply unique_classification (fun X χ => Realized f (P χ) X) ψ
  intro X χ
  obtain ⟨c,rfl⟩ := η.surjective χ
  change η (φ (picClass R X.cls)) = η c ↔ _
  rw [η.injective.eq_iff]
  exact (SpringerEigenmodules.classifies (E := E) φ hφ X c).trans (realized_iff E X c (hP c))

#print axioms realized_iff
#print axioms assignment
end SpringerAssignment
