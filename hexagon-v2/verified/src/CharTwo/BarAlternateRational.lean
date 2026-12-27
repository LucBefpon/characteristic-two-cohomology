import CharTwo.BarAlternateDual
import CharTwo.BarAlternateProduct

/-!
# Equivariance for arbitrary injective resolutions

All comparison maps, lifts, cochains and homotopies are morphisms of
rational representations. Conversely every equivariant map between
the indicated modules arises from a unique distribution-linear one.
-/

namespace CharTwo.Bar.Alternate
noncomputable section
open FiniteGroup AffineGroup Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [Module.Finite K A] (R S : Model (Dual.augmentation G))

namespace Model

def totalRep : Comodule G R.space := ofModule G R.space

def termRep (n : ℕ) : Comodule G (R.term n) := ofModule G (R.term n)

theorem injective_rep (n : ℕ) : IsInjective G (R.termRep n) :=
  injective_of_module G (R.injective n)

theorem step_rep (n : ℕ) : (R.termRep n).Intertwines (R.termRep (n+1))
    ((R.step n).restrictScalars K) := equivariant G _

theorem start_rep : (FiniteGroup.trivial G).Intertwines (R.termRep 0)
    (R.beginMap.restrictScalars K) := equivariant G _

theorem total_rep : R.totalRep.Intertwines R.totalRep (R.d.restrictScalars K) := equivariant G _

theorem cochain_iff (f : Ground (Dual.augmentation G) →ₗ[K] R.space) :
    (FiniteGroup.trivial G).Intertwines R.totalRep f ↔
      ∃! F : R.Cochain, F.restrictScalars K = f := by
  rw [FiniteGroup.trivial,totalRep,equivariant_iff]
  refine ⟨?_,fun ⟨t,h,_⟩ => ⟨t,h⟩⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,rfl,fun a ha => LinearMap.ext fun x => LinearMap.congr_fun ha x⟩

theorem arrow_iff (f : R.space →ₗ[K] S.space) :
    R.totalRep.Intertwines S.totalRep f ↔
      ∃! F : R.Arrow S, F.restrictScalars K = f := by
  rw [totalRep,totalRep,equivariant_iff]
  refine ⟨?_,fun ⟨t,h,_⟩ => ⟨t,h⟩⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,rfl,fun a ha => LinearMap.ext fun x => LinearMap.congr_fun ha x⟩

theorem comparison_iff (f : R.space →ₗ[K] S.space) :
    R.totalRep.Intertwines S.totalRep f ∧ (∀ x, S.d (f x) = f (R.d x)) ∧
    (∀ n, ∀ x ∈ R.term n, f x ∈ S.term n) ∧ (∀ c, f (R.start c) = S.start c) ↔
      ∃! u : R.Comparison S, u.map.restrictScalars K = f := by
  rw [R.arrow_iff S]
  constructor
  · rintro ⟨⟨t,rfl,_⟩,hc,hd,hs⟩
    refine ⟨⟨t,hc,hd,hs⟩,rfl,?_⟩
    rintro ⟨a,ha,hb,he⟩ h
    have : a = t := LinearMap.ext fun x => LinearMap.congr_fun h x
    subst a
    rfl
  · rintro ⟨u,rfl,_⟩
    exact ⟨⟨u.map,rfl,fun a h => LinearMap.ext fun x => LinearMap.congr_fun h x⟩,
      u.chain,u.degree,u.start⟩

theorem gradedHomotopic_iff_rational (q : ℕ) (f g : R.Arrow S) :
    R.GradedHomotopic S q f g ↔
      ∃ h : R.space →ₗ[K] S.space, R.totalRep.Intertwines S.totalRep h ∧
        (∀ x ∈ R.term 0, q = 0 → h x = 0) ∧ (∀ x ∈ R.term 0, h x ∈ S.term (q-1)) ∧
        (∀ n, ∀ x ∈ R.term (n+1), h x ∈ S.term (n+q)) ∧
        ∀ x, S.d (h x) + h (R.d x) = f x - g x := by
  constructor
  · rintro ⟨u,⟨hu,hv,hw⟩,he⟩
    exact ⟨u.restrictScalars K,equivariant G u,hu,hv,hw,fun x => LinearMap.congr_fun he x⟩
  · rintro ⟨h,hh,hu,hv,hw,he⟩
    obtain ⟨u,rfl,_⟩ := (R.arrow_iff S h).mp hh
    exact ⟨u,⟨hu,hv,hw⟩,LinearMap.ext he⟩

theorem representation_resolution :
    (∀ n, IsInjective G (R.termRep n)) ∧
    (FiniteGroup.trivial G).Intertwines (R.termRep 0) (R.beginMap.restrictScalars K) ∧
    (∀ n, (R.termRep n).Intertwines (R.termRep (n+1)) ((R.step n).restrictScalars K)) ∧
    Function.Injective R.beginMap ∧
    LinearMap.range R.beginMap = LinearMap.ker (R.step 0) ∧
    ∀ n, LinearMap.range (R.step n) = LinearMap.ker (R.step (n+1)) := by
  refine ⟨R.injective_rep,R.start_rep,R.step_rep,R.beginMap_injective,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨c,rfl⟩
      exact Subtype.ext (R.d_start c)
    · intro hx
      obtain ⟨c,hc⟩ := (R.exact₀ _ x.property).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
      exact ⟨c,Subtype.ext hc⟩
  · intro n
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (R.d_sq y.val)
    · intro hx
      obtain ⟨y,hy,he⟩ := (R.exact n _ x.property).mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩

end Model

namespace RationalTerms
variable (J : RationalTerms G)

attribute [local instance] Rep.action Rep.tower

def inclusion (n : ℕ) : (J.obj n).space →ₗ[K] J.model.space :=
  (show (J.obj n).space →ₗ[G.Dual] J.model.space from J.terms.incl n).restrictScalars K

theorem inclusion_rep (n : ℕ) : (J.obj n).rep.Intertwines J.model.totalRep (J.inclusion n) := by
  rw [← (J.obj n).rational]
  exact equivariant G (show (J.obj n).space →ₗ[G.Dual] J.model.space from J.terms.incl n)

theorem inclusion_injective (n : ℕ) : Function.Injective (J.inclusion n) :=
  J.terms.incl_injective n

theorem inclusion_range (n : ℕ) :
    LinearMap.range (J.inclusion n) = (J.model.term n).restrictScalars K := by
  ext x
  rfl

theorem inclusion_start (c : Ground (Dual.augmentation G)) :
    J.model.start c = J.inclusion 0 (J.start c) := rfl

theorem inclusion_d (n : ℕ) (x : (J.obj n).space) :
    J.model.d (J.inclusion n x) = J.inclusion (n+1) (J.d n x) := J.model_d n x

end RationalTerms

end
end CharTwo.Bar.Alternate
