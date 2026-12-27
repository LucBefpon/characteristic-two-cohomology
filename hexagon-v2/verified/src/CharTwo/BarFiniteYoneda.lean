import CharTwo.BarFiniteYonedaRationalNatural

/-!
# Finite-dimensional Yoneda extensions of the trivial first-kernel representation

For every finite type affine group scheme in characteristic two, finite
rational extension classes agree with unrestricted Yoneda classes. Their
direct sum, with Yoneda splice and Baer sum, is isomorphic as a graded
algebra to the derived endomorphism algebra used in the manuscript.
Restriction is the actual restriction of all middle representations.
-/

namespace CharTwo.AffineGroup
open Bar.Yoneda.Rational Bar.Yoneda.Rational.Extension
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    (G : AffineGroup K A) {p q : ℕ}
attribute [local instance] finite_first finite_dist


abbrev FiniteSequence := Extension G.firstGroup
abbrev FiniteYonedaDegree := Classes G.firstGroup
abbrev FiniteYonedaExt := Graded G.firstGroup
abbrev FiniteYonedaGrade := Graded.grade G.firstGroup

/-- The normalized injective resolution is termwise finite dimensional. -/
theorem first_finite_injectives (n : ℕ) :
    Module.Finite K (Bar.Resolution.term G.aug n) ∧
    Bar.FiniteGroup.IsInjective G.firstGroup (Bar.FiniteGroup.resolutionTerm G.firstGroup n) :=
  ⟨Bar.Yoneda.FiniteTerms.term_finite G.aug n,Bar.FiniteGroup.term_comodule_injective _ n⟩

/-- A common finite rational target for every member of an arbitrary
unrestricted equivalence class. -/
theorem finiteYoneda_target (x : Bar.Yoneda.Extension G.aug q) :
    ∃ r : G.FiniteSequence q, ∀ y, x.Same y → y.Diagram r.toAll :=
  rational_target x

theorem finiteYoneda_classification (x y : G.FiniteSequence q) :
    x.project = y.project ↔ x.toAll.Same y.toAll :=
  project_eq.trans (same_iff x y)

theorem finiteYoneda_common (x y : G.FiniteSequence q) :
    x.project = y.project ↔ ∃ r : G.FiniteSequence q, x.Step r ∧ y.Step r :=
  (G.finiteYoneda_classification x y).trans (common_iff x y)

theorem finiteYoneda_realize {z : Bar.Yoneda.Cycle G.aug} (hz : z.val ∈ Bar.piece K G.Aug q) :
    ∃ e : G.FiniteSequence q, e.toAll.Checks z := realize hz

def finiteYonedaClasses (q : ℕ) : G.FiniteYonedaDegree q ≃ G.YonedaDegree q :=
  allClasses G.firstGroup q

def finiteYonedaDegree (q : ℕ) : G.FiniteYonedaDegree q ≃ ↥(G.Hq q) :=
  (G.finiteYonedaClasses q).trans (G.yonedaDegree q)

def finiteYoneda : G.FiniteYonedaExt ≃ₐ[K] G.YonedaExt := Graded.all G.firstGroup

def finiteYonedaBar : G.FiniteYonedaExt ≃ₐ[K] G.H := G.finiteYoneda.trans G.yonedaBar

def finiteYonedaDerived : G.FiniteYonedaExt ≃ₐ[K] G.FirstExt :=
  G.finiteYoneda.trans G.yonedaDerived

theorem finiteYoneda_coeff (x : G.FiniteYonedaExt) (q : ℕ) :
    (G.finiteYoneda x).coeff q = G.finiteYonedaClasses q (x.coeff q) := rfl

theorem finiteYoneda_project (x : G.FiniteSequence q) :
    G.finiteYoneda (Graded.incl x.project) = Bar.Yoneda.Total.incl x.toAll.project :=
  Graded.all_project x

theorem finiteYoneda_incl (x : G.FiniteYonedaDegree q) :
    G.finiteYonedaBar (Graded.incl x) = (G.finiteYonedaDegree q x).val := Graded.bar_incl x

theorem finiteYoneda_projection (x : G.FiniteYonedaExt) (q : ℕ) :
    Bar.component K G.Aug q (G.finiteYonedaBar x) = (G.finiteYonedaDegree q (x.coeff q)).val :=
  Graded.component_bar x q

theorem finiteYoneda_cycle (x : G.FiniteSequence q) (z : Bar.Yoneda.Cycle G.aug)
    (h : x.toAll.Checks z) :
    G.finiteYonedaDerived (Graded.incl x.project) =
      Bar.Resolution.homotopyClass G.aug (Bar.Resolution.liftCycles G.aug z) := by
  rw [finiteYonedaDerived,AlgEquiv.trans_apply,finiteYoneda_project]
  exact G.yoneda_derived_cycle _ _ h

theorem finiteYoneda_bar_degree (q : ℕ) :
    (G.FiniteYonedaGrade q).map G.finiteYonedaBar.toLinearMap = G.Hq q := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (Graded.bar_degree x).mpr hx
  obtain ⟨x,rfl⟩ := G.finiteYonedaBar.surjective z
  exact fun h => ⟨x,(Graded.bar_degree x).mp h,rfl⟩

theorem finiteYoneda_degree (q : ℕ) :
    (G.FiniteYonedaGrade q).map G.finiteYonedaDerived.toLinearMap = G.FirstExtq q := by
  rw [← G.barExt_degree,← G.finiteYoneda_bar_degree]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨x,hx,rfl⟩

def finiteYonedaDegreeDerived (q : ℕ) : G.FiniteYonedaDegree q ≃ ↥(G.FirstExtq q) :=
  (Graded.gradeEquiv G.firstGroup q).trans
    (G.finiteYonedaDerived.toLinearEquiv.ofSubmodules _ _ (G.finiteYoneda_degree q)).toEquiv

theorem finiteYoneda_surjective {x : G.FirstExt} (h : x ∈ G.FirstExtq q) :
    ∃ e : G.FiniteSequence q, G.finiteYonedaDerived (Graded.incl e.project) = x := by
  rw [← G.finiteYoneda_degree] at h
  obtain ⟨y,hy,rfl⟩ := h
  obtain ⟨e,rfl⟩ := Graded.grade_rep.mp hy
  exact ⟨e,rfl⟩

theorem finiteYoneda_equal (x y : G.FiniteSequence q) :
    G.finiteYonedaDerived (Graded.incl x.project) = G.finiteYonedaDerived (Graded.incl y.project) ↔
      ∃ r : G.FiniteSequence q, x.Step r ∧ y.Step r := by
  rw [G.finiteYonedaDerived.injective.eq_iff,(Graded.incl_injective G.firstGroup q).eq_iff]
  exact G.finiteYoneda_common x y

theorem finiteYoneda_product (x : G.FiniteSequence p) (y : G.FiniteSequence q) :
    G.finiteYonedaDerived (Graded.incl (x.product y).project) =
      G.finiteYonedaDerived (Graded.incl x.project) * G.finiteYonedaDerived (Graded.incl y.project) := by
  rw [Graded.incl_product,map_mul]

theorem finiteYoneda_sum (x y : G.FiniteSequence q) :
    G.finiteYonedaDerived (Graded.incl (x.sum y).project) =
      G.finiteYonedaDerived (Graded.incl x.project) + G.finiteYonedaDerived (Graded.incl y.project) := by
  rw [Graded.incl_sum,map_add]

theorem finiteYoneda_splice (x : Self G.firstGroup p) (y : Self G.firstGroup q) :
    G.finiteYonedaDerived (Graded.incl (positive (x.splice y)).project) =
      G.finiteYonedaDerived (Graded.incl (positive x).project) *
      G.finiteYonedaDerived (Graded.incl (positive y).project) := by
  rw [Graded.incl_splice,map_mul]

theorem finiteYoneda_baer (x y : Self G.firstGroup q) :
    G.finiteYonedaDerived (Graded.incl (positive (x.baer y)).project) =
      G.finiteYonedaDerived (Graded.incl (positive x).project) +
      G.finiteYonedaDerived (Graded.incl (positive y).project) := by
  rw [Graded.incl_baer,map_add]

namespace Hom
variable {G} {J : AffineGroup K B} {L : AffineGroup K C} (f : G.Hom J)

def pullFiniteYoneda : J.FiniteYonedaExt →ₐ[K] G.FiniteYonedaExt := Graded.restrict f.first

theorem pullFiniteYoneda_sequence (x : J.FiniteSequence q) :
    f.pullFiniteYoneda (Graded.incl x.project) = Graded.incl (x.restrict f.first).project :=
  Graded.restrict_project f.first x

theorem pullFiniteYoneda_coeff (x : J.FiniteYonedaExt) (q : ℕ) :
    (f.pullFiniteYoneda x).coeff q = restrictDegree f.first (x.coeff q) :=
  Graded.restrict_coeff f.first x q

theorem pullFiniteYoneda_degree {x : J.FiniteYonedaExt} (h : x ∈ J.FiniteYonedaGrade q) :
    f.pullFiniteYoneda x ∈ G.FiniteYonedaGrade q := Graded.restrict_grade f.first h

theorem pullFiniteYoneda_natural (x : J.FiniteYonedaExt) :
    G.finiteYoneda (f.pullFiniteYoneda x) = f.pullYoneda (J.finiteYoneda x) :=
  Graded.all_restrict f.first x

theorem pullFiniteYoneda_bar (x : J.FiniteYonedaExt) :
    G.finiteYonedaBar (f.pullFiniteYoneda x) = f.pullH (J.finiteYonedaBar x) :=
  Graded.bar_restrict f.first x

theorem pullFiniteYoneda_derived (x : J.FiniteYonedaExt) :
    G.finiteYonedaDerived (f.pullFiniteYoneda x) = f.pullExt (J.finiteYonedaDerived x) := by
  change G.barExt (G.finiteYonedaBar (f.pullFiniteYoneda x)) = f.pullExt (J.barExt (J.finiteYonedaBar x))
  rw [pullFiniteYoneda_bar,pullExt_barExt]

theorem pullFiniteYoneda_id (G : AffineGroup K A) :
    (id G).pullFiniteYoneda = AlgHom.id K G.FiniteYonedaExt := by
  unfold pullFiniteYoneda
  rw [first_id]
  exact Graded.restrict_id _

theorem pullFiniteYoneda_comp (g : J.Hom L) (f : G.Hom J) :
    (g.comp f).pullFiniteYoneda = f.pullFiniteYoneda.comp g.pullFiniteYoneda := by
  unfold pullFiniteYoneda
  rw [first_comp]
  exact Graded.restrict_comp _ _

end Hom

end
end CharTwo.AffineGroup
