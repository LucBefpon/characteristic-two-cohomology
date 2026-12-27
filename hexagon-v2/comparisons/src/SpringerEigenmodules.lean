import PhaseTwo.ManuscriptPicardFactors
import SpringerGlobalSections

/-!
# From the descent classification to the actual eigenmodule

The release factors the pairing of an invertible fractional ideal.
We identify the first factor with the entire eigenspace as an R-module.
Cancellation here uses all the dual factors at once, so the algebra
upstairs need not be a domain.
-/
noncomputable section
namespace SpringerEigenmodules
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Grading
open _root_.PhaseTwo.ManuscriptPicard.Lines
open SpringerAffine SpringerAffine.LineSheaf
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 140000

variable {R A M : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A] [CommGroup M]
    {I J : Submodule R (FractionRing R)} {h : I*J = 1}
    {E : Grading (algebraMap R A) M} {c : M}

def eigenspace (E : Grading (algebraMap R A) M) (c : M) : Submodule R A where
  carrier := {x | E.eig c x}
  zero_mem' := E.zero c
  add_mem' := E.add
  smul_mem' a _ hx := by
    have hm := E.mul ((E.image _).mpr ⟨a,rfl⟩) hx
    rwa [one_mul,← Algebra.smul_def] at hm

namespace Factor
variable (w : Factors E c h)

theorem cancel {a b : A} (he : ∀ j, a*w.v j = b*w.v j) : a = b := by
  have h₁ : (1 : FractionRing R) ∈ I*J := by rw [h]; exact Submodule.one_le.mp le_rfl
  have hr : ∃ r : R, algebraMap R (FractionRing R) r = 1 ∧
      a * algebraMap R A r = b * algebraMap R A r := by
    refine Submodule.mul_induction_on h₁ ?_ ?_
    · intro i hi j hj
      refine ⟨_,pair_map h ⟨i,hi⟩ ⟨j,hj⟩,?_⟩
      rw [w.eq,mul_left_comm a,he,mul_left_comm b]
    rintro _ _ ⟨r,rfl,hr⟩ ⟨s,rfl,hs⟩
    exact ⟨r+s,map_add _ _ _,by rw [map_add,mul_add,mul_add,hr,hs]⟩
  obtain ⟨r,hr,hab⟩ := hr
  have hh : r = 1 := IsFractionRing.injective R _ (hr.trans (map_one _).symm)
  rwa [hh,map_one,mul_one,mul_one] at hab

theorem add (i j : I) : w.u (i+j) = w.u i + w.u j := by
  apply cancel w
  intro y
  rw [add_mul,←w.eq,←w.eq,←w.eq,←map_add]
  congr 1
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_add,pair_map,pair_map,pair_map,Submodule.coe_add,add_mul]

theorem smul (r : R) (i : I) : w.u (r • i) = algebraMap R A r * w.u i := by
  apply cancel w
  intro y
  rw [mul_assoc,←w.eq,←w.eq,pair_smul,map_mul]

def linear : I →ₗ[R] eigenspace E c where
  toFun i := ⟨w.u i,w.hu i⟩
  map_add' i j := Subtype.ext (add w i j)
  map_smul' r i := Subtype.ext ((smul w r i).trans (Algebra.smul_def _ _).symm)

theorem onto (x : eigenspace E c) : ∃ i, w.u i = x.val := by
  have h₁ : (1 : FractionRing R) ∈ I*J := by rw [h]; exact Submodule.one_le.mp le_rfl
  have hr : ∃ r : R, algebraMap R (FractionRing R) r = 1 ∧
      ∃ i, w.u i = algebraMap R A r * x.val := by
    refine Submodule.mul_induction_on h₁ ?_ ?_
    · intro i hi j hj
      obtain ⟨s,hs⟩ := Grading.base_product (E := E) (c := c) x.property (w.hv ⟨j,hj⟩)
      refine ⟨_,pair_map h ⟨i,hi⟩ ⟨j,hj⟩,s • (⟨i,hi⟩ : I),?_⟩
      rw [smul w,hs,w.eq]
      ac_rfl
    rintro _ _ ⟨r,rfl,i,hi⟩ ⟨s,rfl,j,hj⟩
    exact ⟨r+s,map_add _ _ _,i+j,by rw [add w,hi,hj,map_add,add_mul]⟩
  obtain ⟨r,hr,i,hi⟩ := hr
  have hh : r = 1 := IsFractionRing.injective R _ (hr.trans (map_one _).symm)
  exact ⟨i,by rwa [hh,map_one,one_mul] at hi⟩

def equiv (w : Factors E c h) : I ≃ₗ[R] eigenspace E c :=
  LinearEquiv.ofBijective (linear w) ⟨fun _ _ e => w.inj (congrArg Subtype.val e),
    fun x => by obtain ⟨i,hi⟩ := onto w x; exact ⟨i,Subtype.ext hi⟩⟩

end Factor

theorem class_space {x : ClassGroup R} (hc : E.Classifies x c) :
    ∃ u : Line R (eigenspace E c), picClass R (Lines.mk u) = x := by
  obtain ⟨I,rfl,hI⟩ := hc
  obtain ⟨w⟩ := extract_factors I.mul_inv hI
  have e := (Factor.equiv w).symm
  exact ⟨line_iff.mpr ⟨I,⟨e⟩⟩,Lines.value _ (I := I) e⟩

variable (φ : ClassGroup R ≃* M)
    (hφ : ∀ x c, φ x = c ↔ E.Classifies x c)
include hφ

theorem character_space (c : M) :
    ∃ u : Line R (eigenspace E c), φ (picClass R (Lines.mk u)) = c := by
  obtain ⟨u,hu⟩ := class_space ((hφ _ c).mp (φ.apply_symm_apply c))
  exact ⟨u,by rw [hu,φ.apply_symm_apply]⟩

theorem classifies (X : LineSheaf R) (c : M) :
    φ (picClass R X.cls) = c ↔ Nonempty (Γ X ≃ₗ[R] eigenspace E c) := by
  obtain ⟨u,hu⟩ := character_space φ hφ c
  rw [← Lines.eq_iff X.genericFrame.line u]
  change φ (picClass R X.cls) = c ↔ X.cls = Lines.mk u
  exact ⟨fun e => (picClass R).injective (φ.injective (e.trans hu.symm)),fun e => by rw [e,hu]⟩

#print axioms Factor.cancel
#print axioms Factor.equiv
#print axioms class_space
#print axioms character_space
#print axioms classifies
end SpringerEigenmodules
