import Extension.FaceData
import CharTwo.StrongCartan
import CharTwo.StrongModule
import CharTwo.FamilyFieldsSplitting
import CharTwo.BarStrong
import CharTwo.BarHeightRational
import CharTwo.StrongPolynomialPairing
import CharTwo.VertexDuality
import CharTwo.VertexFPairing
import CharTwo.VertexHeightGorenstein
import CharTwo.VertexCartanHeight
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The face Cartan algebra `cartanFace d J` and Proposition `prop:cartan`

For every opposition-stable subset `J ⊆ simpleRoots d.roots` (including `J = ∅` and
`J = simpleRoots d.roots`), this module constructs the face Cartan algebra
`cartanFace d J := ↥(cartanFaceFamily d J).sums` (`⨁_{λ ∈ face d J} ∇(λ)`) and proves:

1. **Equivariant graded algebra retract**: `faceIncl : cartanFace d J →ₐ[K] d.Cartan` and
   `faceProj : d.Cartan →ₐ[K] cartanFace d J` with `faceProj.comp faceIncl = AlgHom.id K _`,
   exact kernel `⨁_{λ ∉ face d J} ∇(λ)`, height/degree grading compatibility, and
   `G`-equivariance for the rational left-translation actions.
2. **Immediate algebraic & singularity conclusions** from retracting `d.Cartan`:
   `IsDomain`, `Algebra.FiniteType K`, `FRegular.Strong`, `StronglyFRegular`,
   `IsIntegrallyClosed`, and weight-graded `(cartanFace d J)^U ≃ₐ[K] AddMonoidAlgebra K (face d J)`.
3. **Partial-cell Cartier operator** on `R_out := d.roots \ subsystem d J` with shift
   `δ_J = deltaFace d J`: constructs `partialCell`, proves `Stable`, `Full`, existence of
   `a_J = traceOpIn x_full ∈ ∇(δ_J)` with `traceOpOut a_J = 1`, `G`-equivariance of `h_J.op`,
   `Reaches h_J.op z_J` via valuative integrality of `a_J` over `K[G · z_J]`, and concludes
   `Exhaustive h_J.op`.
4. **Exact Krull dimension**: `ringKrullDim (cartanFace d J) = ↑(D_J d J)`.
5. **Proposition `prop:cartan`**: exact Artinian pairing & shift identities in both height and
   degree gradings, `Gorenstein (cartanFace d J)`, unconditional canonical module generator
   with shift `-h(δ_J)`, and degree canonical module generator with shift `-d(δ_J)`.
6. **Filtered transfer**: lifts `IsDomain`, `Algebra.FiniteType K`, exact Krull dimension,
   `Gorenstein`, `FRegular.Strong`, `StronglyFRegular`, and `IsIntegrallyClosed` to any filtered
   algebra `R` with `gr_W R ≃ cartanFace d J`, its polynomial extension `Polynomial R`, and its
   positive height Rees algebra `W.rees`.
-/

namespace CharTwo.Extension.FaceCartan
noncomputable section

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.FaceData
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.Vertex.Positive
open CharTwo.AffineGroup.Cartier MvPolynomial AddMonoidAlgebra
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-! ### Part 1: Face Cartan algebra, gradings, and equivariant retract -/

section Retract

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

/-- The indexed family of costandard modules `∇(λ)` over `λ ∈ face d J`. -/
def cartanFaceFamily : IndexedAlgebra K (G.Point K → K) (face d J) where
  space i := d.nabla i.val
  one := d.nabla_one
  mul := d.nabla_mul

/-- The face Cartan algebra `⨁_{λ ∈ face d J} ∇(λ)`. -/
abbrev cartanFace := ↥(cartanFaceFamily d J).sums

/-- Canonical inclusion of monoids `face d J →+ d.Λ`. -/
def faceToΛ : face d J →+ d.Λ where
  toFun i := ⟨i.val, i.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Infinite K] in
@[simp] theorem faceToΛ_val (i : face d J) : (faceToΛ d J i).val = i.val := rfl

omit [Infinite K] in
theorem faceToΛ_injective : Function.Injective (faceToΛ d J) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : d.Λ → F.P) h)

private theorem mapDomain_inj_apply {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (l : α →₀ M) (a : α) :
    Finsupp.mapDomain f l (f a) = l a := by
  induction l using Finsupp.induction with
  | zero => simp
  | single_add b m s _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
    by_cases hba : a = b
    · subst hba; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hba, Finsupp.single_eq_of_ne (fun h => hba (hf h))]

/-- Homogeneous piece of `cartanFace d J` for an additive integer weight function `f`. -/
def cartanFacePiece (f : F.P → ℤ) (q : ℤ) : Submodule K (cartanFace d J) where
  carrier := {a | ∀ i : face d J, f i.val ≠ q → a.val.coeff i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by
    change (x.val + y.val).coeff i = 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx _ hi, hy _ hi, add_zero]
  smul_mem' c x hx i hi := by
    change (c • x.val).coeff i = 0
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx _ hi, smul_zero]

abbrev faceDegreePart (q : ℤ) (x : cartanFace d J) : Prop :=
  x ∈ cartanFacePiece d J d.degree q

abbrev faceHeightPart (q : ℤ) (x : cartanFace d J) : Prop :=
  x ∈ cartanFacePiece d J d.height q

def faceDegreeGrading : Regular.Grading (algebraMap K (cartanFace d J)) (faceDegreePart d J) :=
  Indexed.grading (cartanFaceFamily d J) (fun i => d.degree i.val)
    (fun i j => d.degree_add i.val j.val) (fun i => d.degree_nonneg (faceToΛ d J i))

def faceHeightGrading : Regular.Grading (algebraMap K (cartanFace d J)) (faceHeightPart d J) :=
  Indexed.grading (cartanFaceFamily d J) (fun i => d.height i.val)
    (fun i j => d.height_add i.val j.val) (fun i => d.height_nonneg (faceToΛ d J i))

/-- Canonical inclusion `cartanFace d J →ₐ[K] d.Cartan`. -/
def faceIncl : cartanFace d J →ₐ[K] d.Cartan :=
  ((AddMonoidAlgebra.mapDomainAlgHom K (G.Point K → K) (faceToΛ d J)).comp
    (cartanFaceFamily d J).sums.val).codRestrict d.cartanFamily.sums (by
      intro x i
      classical
      change (Finsupp.mapDomain (faceToΛ d J) x.val.coeff) i ∈ d.nabla i.val
      by_cases hi : i.val ∈ face d J
      · let j : face d J := ⟨i.val, hi⟩
        have heq : faceToΛ d J j = i := Subtype.ext rfl
        rw [← heq, mapDomain_inj_apply (faceToΛ_injective d J)]
        exact x.property j
      · have hnot : i ∉ Set.range (faceToΛ d J) := by
          rintro ⟨j, hj⟩
          exact hi (by rw [← congrArg (Subtype.val : d.Λ → F.P) hj]; exact j.property)
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot]
        exact (d.nabla i.val).zero_mem)

theorem faceIncl_coeff (x : cartanFace d J) (i : d.Λ) :
    (faceIncl d J x).val.coeff i =
      if hi : i.val ∈ face d J then x.val.coeff ⟨i.val, hi⟩ else 0 := by
  change (Finsupp.mapDomain (faceToΛ d J) x.val.coeff) i = _
  by_cases hi : i.val ∈ face d J
  · rw [dite_eq_left hi]
    let j : face d J := ⟨i.val, hi⟩
    have heq : i = faceToΛ d J j := Subtype.ext rfl
    calc (Finsupp.mapDomain (faceToΛ d J) x.val.coeff) i
        = (Finsupp.mapDomain (faceToΛ d J) x.val.coeff) (faceToΛ d J j) := by rw [← heq]
      _ = x.val.coeff j := mapDomain_inj_apply (faceToΛ_injective d J) x.val.coeff j
  · rw [dite_eq_right hi]
    have hnot : i ∉ Set.range (faceToΛ d J) := by
      rintro ⟨j, hj⟩
      exact hi (by rw [← congrArg (Subtype.val : d.Λ → F.P) hj]; exact j.property)
    exact Finsupp.mapDomain_of_notMem_range _ _ hnot

theorem faceIncl_coeff_mem (x : cartanFace d J) (i : face d J) :
    (faceIncl d J x).val.coeff (faceToΛ d J i) = x.val.coeff i := by
  rw [faceIncl_coeff, faceToΛ_val, dite_eq_left i.property]

theorem faceIncl_incl (i : face d J) (u : (cartanFaceFamily d J).space i) :
    faceIncl d J ((cartanFaceFamily d J).incl i u) = d.cartanFamily.incl (faceToΛ d J i) u := by
  apply Indexed.ext
  intro j
  rw [faceIncl_coeff]
  by_cases hj : j.val ∈ face d J
  · rw [dite_eq_left hj]
    change ((AddMonoidAlgebra.single i u.val).coeff ⟨j.val, hj⟩) =
      (AddMonoidAlgebra.single (faceToΛ d J i) u.val).coeff j
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases hji : (⟨j.val, hj⟩ : face d J) = i
    · have hje : j = faceToΛ d J i := Subtype.ext (congrArg (Subtype.val : face d J → F.P) hji)
      rw [hji, hje, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hje : j ≠ faceToΛ d J i := fun heq => hji (Subtype.ext (congrArg (Subtype.val : d.Λ → F.P) heq))
      rw [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hje]
  · rw [dite_eq_right hj]
    have hje : j ≠ faceToΛ d J i := fun heq => hj (heq ▸ i.property)
    change (0 : G.Point K → K) = (AddMonoidAlgebra.single (faceToΛ d J i) u.val).coeff j
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hje]

theorem faceIncl_injective : Function.Injective (faceIncl d J) := by
  intro x y hxy
  apply Indexed.ext
  intro i
  have := congrArg (fun z : d.Cartan => z.val.coeff (faceToΛ d J i)) hxy
  rwa [faceIncl_coeff_mem, faceIncl_coeff_mem] at this

theorem faceIncl_degree (q : ℤ) (x : cartanFace d J) :
    d.degreePart q (faceIncl d J x) ↔ faceDegreePart d J q x := by
  constructor
  · intro hx i hi
    have := hx (faceToΛ d J i) hi
    rwa [faceIncl_coeff_mem] at this
  · intro hx i hi
    rw [faceIncl_coeff]
    split
    · next hmem => exact hx ⟨i.val, hmem⟩ hi
    · rfl

theorem faceIncl_height (q : ℤ) (x : cartanFace d J) :
    d.heightPart q (faceIncl d J x) ↔ faceHeightPart d J q x := by
  constructor
  · intro hx i hi
    have := hx (faceToΛ d J i) hi
    rwa [faceIncl_coeff_mem] at this
  · intro hx i hi
    rw [faceIncl_coeff]
    split
    · next hmem => exact hx ⟨i.val, hmem⟩ hi
    · rfl

private def faceProjLin : d.Cartan →ₗ[K] cartanFace d J where
  toFun x := ⟨AddMonoidAlgebra.ofCoeff
    (x.val.coeff.comapDomain (faceToΛ d J) (faceToΛ_injective d J).injOn),
    fun i => x.property (faceToΛ d J i)⟩
  map_add' _ _ := Indexed.ext _ fun _ => rfl
  map_smul' _ _ := Indexed.ext _ fun _ => rfl

private theorem faceProjLin_incl (i : d.Λ) (u : d.cartanFamily.space i) :
    faceProjLin d J (d.cartanFamily.incl i u) =
      if hi : i.val ∈ face d J then
        (cartanFaceFamily d J).incl ⟨i.val, hi⟩ ⟨u.val, u.property⟩
      else 0 := by
  apply Indexed.ext
  intro k
  change (AddMonoidAlgebra.single i u.val).coeff (faceToΛ d J k) = _
  rw [AddMonoidAlgebra.coeff_single]
  by_cases hi : i.val ∈ face d J
  · rw [dite_eq_left hi]
    change (Finsupp.single i u.val) (faceToΛ d J k) =
      (AddMonoidAlgebra.single (⟨i.val, hi⟩ : face d J) u.val).coeff k
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hki : k = ⟨i.val, hi⟩
    · have hke : faceToΛ d J k = i := Subtype.ext (congrArg (Subtype.val : face d J → F.P) hki)
      rw [hke, hki, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hke : faceToΛ d J k ≠ i := fun heq => hki (Subtype.ext (congrArg (Subtype.val : d.Λ → F.P) heq))
      rw [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hke]
  · rw [dite_eq_right hi]
    have hke : faceToΛ d J k ≠ i := fun heq => hi (heq ▸ k.property)
    rw [Finsupp.single_eq_of_ne hke]
    rfl

/-- Algebra projection `d.Cartan →ₐ[K] cartanFace d J` sending `∇(λ)` (`λ ∉ face d J`) to `0`. -/
def faceProj (hJ : J ⊆ d.roots) : d.Cartan →ₐ[K] cartanFace d J :=
  have h1 : faceProjLin d J 1 = 1 := by
    apply Indexed.ext
    intro i
    change (AddMonoidAlgebra.single (0 : d.Λ) (1 : G.Point K → K)).coeff (faceToΛ d J i) =
      (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff i
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases hi : i = 0
    · rw [hi, map_zero, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hi' : faceToΛ d J i ≠ 0 := fun h => hi (faceToΛ_injective d J (h.trans (map_zero _).symm))
      rw [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi']
  { toFun := faceProjLin d J
    map_zero' := map_zero (faceProjLin d J)
    map_add' := map_add (faceProjLin d J)
    map_one' := h1
    map_mul' := fun x y => by
      induction x using d.cartanFamily.induction with
      | zero => rw [zero_mul, map_zero, zero_mul]
      | add x₁ x₂ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]
      | hom i u =>
        induction y using d.cartanFamily.induction with
        | zero => rw [mul_zero, map_zero, mul_zero]
        | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
        | hom j v =>
          rw [d.cartanFamily.incl_mul, faceProjLin_incl, faceProjLin_incl, faceProjLin_incl]
          by_cases hij : (i + j).val ∈ face d J
          · have ⟨hi, hj⟩ := (face_add_iff hJ i.property j.property).mp hij
            rw [dite_eq_left hij, dite_eq_left hi, dite_eq_left hj,
              (cartanFaceFamily d J).incl_mul]
            rfl
          · rw [dite_eq_right hij]
            by_cases hi : i.val ∈ face d J
            · have hj : j.val ∉ face d J := fun hj =>
                hij ((face_add_iff hJ i.property j.property).mpr ⟨hi, hj⟩)
              rw [dite_eq_right hj, mul_zero]
            · rw [dite_eq_right hi, zero_mul]
    commutes' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h1] }

theorem faceProj_coeff (hJ : J ⊆ d.roots) (x : d.Cartan) (i : face d J) :
    (faceProj d J hJ x).val.coeff i = x.val.coeff (faceToΛ d J i) := rfl

theorem faceProj_comp_faceIncl (hJ : J ⊆ d.roots) :
    (faceProj d J hJ).comp (faceIncl d J) = AlgHom.id K (cartanFace d J) := by
  apply AlgHom.ext
  intro x
  apply Indexed.ext
  intro i
  rw [AlgHom.comp_apply, AlgHom.id_apply, faceProj_coeff, faceIncl_coeff_mem]

theorem faceProj_faceIncl (hJ : J ⊆ d.roots) (x : cartanFace d J) :
    faceProj d J hJ (faceIncl d J x) = x :=
  AlgHom.congr_fun (faceProj_comp_faceIncl d J hJ) x

theorem faceProj_surjective (hJ : J ⊆ d.roots) : Function.Surjective (faceProj d J hJ) :=
  Function.RightInverse.surjective (faceProj_faceIncl d J hJ)

theorem mem_ker_faceProj (hJ : J ⊆ d.roots) (x : d.Cartan) :
    x ∈ RingHom.ker (faceProj d J hJ) ↔ ∀ i : face d J, x.val.coeff (faceToΛ d J i) = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro hx i
    have := congrArg (fun z : cartanFace d J => z.val.coeff i) hx
    exact this
  · intro hx
    apply Indexed.ext
    intro i
    exact hx i

theorem faceProj_degree (hJ : J ⊆ d.roots) (q : ℤ) {x : d.Cartan} (hx : d.degreePart q x) :
    faceDegreePart d J q (faceProj d J hJ x) :=
  fun i hi => hx (faceToΛ d J i) hi

theorem faceProj_height (hJ : J ⊆ d.roots) (q : ℤ) {x : d.Cartan} (hx : d.heightPart q x) :
    faceHeightPart d J q (faceProj d J hJ x) :=
  fun i hi => hx (faceToΛ d J i) hi

/-- Pointwise left-translation action condition on `cartanFace d J`. -/
def FaceTranslates (Z : G.AlgebraAction (cartanFace d J)) : Prop :=
  ∀ (g : G.Point K) (z : cartanFace d J) (i : face d J) (y : G.Point K),
    (Z.act g z).val.coeff i y = z.val.coeff i (g⁻¹ * y)

theorem translates_coeff_zero_stable {Z : G.AlgebraAction d.Cartan}
    (hd : G.separating) (hZ : d.Translates Z) {z : d.Cartan} {i : d.Λ}
    (hz : z.val.coeff i = 0) (u : G.Dual) :
    (Z.rep.action u z).val.coeff i = 0 := by
  funext y
  let t : K ⊗[K] A := TensorProduct.map (d.sectionValue i y) LinearMap.id (Z.ρ z)
  have ht0 : t = 0 := by
    apply hd.specialize_ext (B := K)
    intro g
    rw [map_zero]
    have hsp : specialize K g t = d.sectionValue i y (Z.act g z) := by
      rw [specialize_apply]
      change Bar.FiniteGroup.slice (G.pointDual g).lin
        (TensorProduct.map (d.sectionValue i y) LinearMap.id (Z.ρ z)) = _
      rw [Bar.FiniteGroup.slice_map]
      exact congrArg (d.sectionValue i y) (Z.act_apply g z).symm
    rw [hsp]
    change (Z.act g z).val.coeff i y = 0
    rw [hZ g z i y, hz]
    rfl
  have hslice : Bar.FiniteGroup.slice u.lin t = d.sectionValue i y (Z.rep.action u z) :=
    Bar.FiniteGroup.slice_map _ _ _
  change d.sectionValue i y (Z.rep.action u z) = 0
  rw [← hslice, ht0, map_zero]

/-- Rational `G`-action on `cartanFace d J` making both `faceIncl` and `faceProj` `G`-equivariant. -/
theorem faceAction_of_cartan (hJ : J ⊆ d.roots) (hd : G.separating)
    {Z : G.AlgebraAction d.Cartan} (hZ : d.Translates Z) :
    ∃ ZJ : G.AlgebraAction (cartanFace d J),
      FaceTranslates d J ZJ ∧
      ZJ.Equivariant Z (faceIncl d J) ∧
      Z.Equivariant ZJ (faceProj d J hJ) := by
  have hstab : ∀ (u : G.Dual) (x : cartanFace d J),
      Z.rep.action u (faceIncl d J x) ∈ (faceIncl d J).range := by
    intro u x
    refine ⟨faceProj d J hJ (Z.rep.action u (faceIncl d J x)), ?_⟩
    apply Indexed.ext
    intro i
    change (faceIncl d J _).val.coeff i = _
    rw [faceIncl_coeff]
    by_cases hi : i.val ∈ face d J
    · rw [dite_eq_left hi, faceProj_coeff]; rfl
    · rw [dite_eq_right hi]
      have hz : (faceIncl d J x).val.coeff i = 0 := by
        rw [faceIncl_coeff, dite_eq_right hi]
      exact (translates_coeff_zero_stable d hd hZ hz u).symm
  obtain ⟨ZJ, hEqIncl⟩ :=
    AlgebraAction.exists_of_injective Z (faceIncl d J) (faceIncl_injective d J) hstab
  have htr : FaceTranslates d J ZJ := by
    intro g z i y
    have h1 : faceIncl d J (ZJ.act g z) = Z.act g (faceIncl d J z) :=
      (AlgebraAction.Equivariant.on_act hEqIncl g z).symm
    have h2 := congrArg (fun w : d.Cartan => w.val.coeff (faceToΛ d J i) y) h1
    rw [faceIncl_coeff_mem, hZ g (faceIncl d J z) (faceToΛ d J i) y, faceIncl_coeff_mem] at h2
    exact h2
  have hEqProj : Z.Equivariant ZJ (faceProj d J hJ) := by
    rw [AlgebraAction.equivariant_action]
    intro u z
    have hker : z - faceIncl d J (faceProj d J hJ z) ∈ RingHom.ker (faceProj d J hJ) := by
      rw [RingHom.mem_ker, map_sub, faceProj_faceIncl, sub_self]
    have hker_zero : ∀ i : face d J,
        (z - faceIncl d J (faceProj d J hJ z)).val.coeff (faceToΛ d J i) = 0 :=
      (mem_ker_faceProj d J hJ _).mp hker
    have hact_zero : faceProj d J hJ (Z.rep.action u (z - faceIncl d J (faceProj d J hJ z))) = 0 := by
      apply Indexed.ext
      intro i
      rw [faceProj_coeff]
      exact translates_coeff_zero_stable d hd hZ (hker_zero i) u
    have hlin : faceProj d J hJ (Z.rep.action u z) =
        faceProj d J hJ (Z.rep.action u (faceIncl d J (faceProj d J hJ z))) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      exact hact_zero
    rw [hlin, AlgebraAction.Equivariant.on_rep hEqIncl, faceProj_faceIncl]
  exact ⟨ZJ, htr, hEqIncl, hEqProj⟩

end Retract

/-! ### Part 2: Immediate singularity conclusions and weight-graded `U`-invariants -/

section ImmediateConclusions

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
  {J : Finset F.P}

theorem cartanFace_domain (red : G.Reductive) : IsDomain (cartanFace d J) := by
  let := d.cartan_domain red
  exact Function.Injective.isDomain (faceIncl d J).toRingHom (faceIncl_injective d J)

theorem cartanFace_finiteType (red : G.Reductive) (hJ : J ⊆ d.roots) :
    Algebra.FiniteType K (cartanFace d J) := by
  obtain ⟨hft, _, _, _, _⟩ := d.cartan_inputs red
  exact Algebra.FiniteType.of_surjective (faceProj d J hJ) (faceProj_surjective d J hJ)

theorem cartanFace_strong (red : G.Reductive) (hJ : J ⊆ d.roots) :
    FRegular.Strong (cartanFace d J) := by
  refine (d.cartan_strong red).retract (faceIncl d J).toRingHom
    (faceProj d J hJ).toAddMonoidHom ?_ (map_one (faceProj d J hJ))
  intro x y
  change faceProj d J hJ (faceIncl d J x * y) = x * faceProj d J hJ y
  rw [map_mul, faceProj_faceIncl]

theorem cartanFace_stronglyFRegular (red : G.Reductive) (hJ : J ⊆ d.roots) :
    StronglyFRegular (cartanFace d J) := by
  let := cartanFace_domain d red (J := J)
  let := cartanFace_finiteType d red hJ
  exact StronglyFRegular.of_affine K (cartanFace_strong d red hJ)

theorem cartanFace_normal (red : G.Reductive) (hJ : J ⊆ d.roots) :
    IsIntegrallyClosed (cartanFace d J) := by
  let := cartanFace_domain d red (J := J)
  let : CharP (cartanFace d J) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (cartanFace d J)) 2 (by decide)
  exact FamilyFields.strong_isIntegrallyClosed (cartanFace_strong d red hJ)

/-- Existence of the rational left-translation `G`-action on `cartanFace d J` compatible with
the retract `(faceIncl, faceProj)`. -/
theorem faceAction_exists (red : G.Reductive) (hJ : J ⊆ d.roots) :
    ∃ (Z : G.AlgebraAction d.Cartan) (ZJ : G.AlgebraAction (cartanFace d J)),
      d.Translates Z ∧ FaceTranslates d J ZJ ∧
      ZJ.Equivariant Z (faceIncl d J) ∧ Z.Equivariant ZJ (faceProj d J hJ) := by
  have b := (d.both red).2
  obtain ⟨e⟩ := b.tate_weights.height
  obtain ⟨_, Z, _, hZ, _⟩ := e.rational (G.separating_of_smooth red.smooth)
  obtain ⟨ZJ, htr, hEqI, hEqP⟩ := faceAction_of_cartan d J hJ (G.separating_of_smooth red.smooth) hZ
  exact ⟨Z, ZJ, hZ, htr, hEqI, hEqP⟩

/-- Weight-graded `K`-algebra isomorphism `(cartanFace d J)^U ≃ₐ[K] AddMonoidAlgebra K (face d J)`. -/
structure FaceUpperIso (d : F.Data) (J : Finset F.P) (ZJ : G.AlgebraAction (cartanFace d J)) where
  equiv : ZJ.upperFixed F ≃ₐ[K] AddMonoidAlgebra K (face d J)
  weight : ∀ (a : F.P) (x : ZJ.upperFixed F),
    x.val ∈ d.weight ZJ.rep a ↔ ∀ i : face d J, i.val ≠ a → (equiv x).coeff i = 0

/-- For every `J ⊆ d.roots`, `(cartanFace d J)^U ≃ₐ[K] AddMonoidAlgebra K (face d J)` as
weight-graded `K`-algebras. -/
theorem cartanFace_upper (red : G.Reductive) {ZJ : G.AlgebraAction (cartanFace d J)}
    (hZJ : FaceTranslates d J ZJ) :
    Nonempty (FaceUpperIso d J ZJ) := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  let ev1Fun : cartanFace d J → AddMonoidAlgebra K (face d J) := fun x =>
    AddMonoidAlgebra.ofCoeff (x.val.coeff.mapRange (fun f => f 1) rfl)
  have hev1_add : ∀ x y : cartanFace d J, ev1Fun (x + y) = ev1Fun x + ev1Fun y := fun x y => by
    apply AddMonoidAlgebra.ext; ext i
    change (x.val + y.val).coeff i 1 = x.val.coeff i 1 + y.val.coeff i 1
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
  let ev1 : cartanFace d J →ₐ[K] AddMonoidAlgebra K (face d J) :=
    { toFun := ev1Fun
      map_zero' := by apply AddMonoidAlgebra.ext; ext i; rfl
      map_one' := by
        apply AddMonoidAlgebra.ext; ext i
        change (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff i 1 =
          (AddMonoidAlgebra.single (0 : face d J) (1 : K)).coeff i
        rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
        by_cases hi : i = 0
        · rw [hi, Finsupp.single_eq_same, Finsupp.single_eq_same]; rfl
        · rw [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi]; rfl
      map_add' := hev1_add
      map_mul' := fun x y => by
        induction x using (cartanFaceFamily d J).induction with
        | zero => rw [zero_mul]; apply AddMonoidAlgebra.ext; ext i; simp [ev1Fun]
        | add x₁ x₂ ih₁ ih₂ => rw [add_mul, hev1_add, ih₁, ih₂, ← add_mul, hev1_add]
        | hom i u =>
          induction y using (cartanFaceFamily d J).induction with
          | zero => rw [mul_zero]; apply AddMonoidAlgebra.ext; ext k; simp [ev1Fun]
          | add y₁ y₂ ih₁ ih₂ => rw [mul_add, hev1_add, ih₁, ih₂, ← mul_add, hev1_add]
          | hom j v =>
            rw [(cartanFaceFamily d J).incl_mul]
            apply AddMonoidAlgebra.ext; ext k
            change (AddMonoidAlgebra.single (i + j) (u.val * v.val)).coeff k 1 =
              (ev1Fun ((cartanFaceFamily d J).incl i u) *
               ev1Fun ((cartanFaceFamily d J).incl j v)).coeff k
            have hsingle : ∀ (a : face d J) (w : (cartanFaceFamily d J).space a),
                ev1Fun ((cartanFaceFamily d J).incl a w) = AddMonoidAlgebra.single a (w.val 1) := by
              intro a w; apply AddMonoidAlgebra.ext; ext m
              change (AddMonoidAlgebra.single a w.val).coeff m 1 = (AddMonoidAlgebra.single a (w.val 1)).coeff m
              rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
              by_cases hma : m = a
              · rw [hma, Finsupp.single_eq_same, Finsupp.single_eq_same]
              · rw [Finsupp.single_eq_of_ne hma, Finsupp.single_eq_of_ne hma]; rfl
            rw [hsingle, hsingle, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
              AddMonoidAlgebra.coeff_single]
            by_cases hk : k = i + j
            · rw [hk, Finsupp.single_eq_same, Finsupp.single_eq_same]; rfl
            · rw [Finsupp.single_eq_of_ne hk, Finsupp.single_eq_of_ne hk]; rfl
      commutes' := fun c => by
        apply AddMonoidAlgebra.ext; ext i
        change (algebraMap K (AddMonoidAlgebra (G.Point K → K) (face d J)) c).coeff i 1 =
          (algebraMap K (AddMonoidAlgebra K (face d J)) c).coeff i
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
          AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
        by_cases hi : i = 0
        · rw [hi, Finsupp.single_eq_same, Finsupp.single_eq_same]; rfl
        · rw [Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi]; rfl }
  have hev1_coeff : ∀ (x : cartanFace d J) (i : face d J),
      (ev1 x).coeff i = x.val.coeff i 1 := fun _ _ => rfl
  let toFun : ZJ.upperFixed F →ₐ[K] AddMonoidAlgebra K (face d J) :=
    ev1.comp (ZJ.upperFixed F).val
  let topAt (i : face d J) : cartanFace d J :=
    (cartanFaceFamily d J).incl i (p.normalized (faceToΛ d J i)).f
  have htop_fixed : ∀ (i : face d J), topAt i ∈ ZJ.upperFixed F := by
    intro i u hu
    apply Indexed.ext
    intro j
    funext y
    rw [hZJ u (topAt i) j y]
    change (AddMonoidAlgebra.single i (p.normalized (faceToΛ d J i)).f.val).coeff j (u⁻¹ * y) =
      (AddMonoidAlgebra.single i (p.normalized (faceToΛ d J i)).f.val).coeff j y
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hji : j = i
    · rw [hji, Finsupp.single_eq_same]
      have hfix := (p.normalized (faceToΛ d J i)).fixed u hu
      exact congrArg (fun f : d.nabla i.val => f.val y) hfix
    · rw [Finsupp.single_eq_of_ne hji]; rfl
  have htop_mul : ∀ (i j : face d J), topAt i * topAt j = topAt (i + j) := by
    intro i j
    apply Indexed.ext
    intro k
    have hm := (cartanFaceFamily d J).incl_mul (i := i) (j := j)
      (p.normalized (faceToΛ d J i)).f (p.normalized (faceToΛ d J j)).f
    change ((cartanFaceFamily d J).incl i (p.normalized (faceToΛ d J i)).f *
      (cartanFaceFamily d J).incl j (p.normalized (faceToΛ d J j)).f).val.coeff k =
      ((cartanFaceFamily d J).incl (i + j) (p.normalized (faceToΛ d J (i + j))).f).val.coeff k
    rw [hm]
    have hval : (p.normalized (faceToΛ d J i)).f.val * (p.normalized (faceToΛ d J j)).f.val =
        (p.normalized (faceToΛ d J (i + j))).f.val := by
      rw [← p.topSection_regular (faceToΛ d J i), ← p.topSection_regular (faceToΛ d J j),
        ← map_mul G.regular, p.topSection_mul, ← map_add (faceToΛ d J), p.topSection_regular]
    change (AddMonoidAlgebra.single (i + j) ((p.normalized (faceToΛ d J i)).f.val *
      (p.normalized (faceToΛ d J j)).f.val)).coeff k =
      (AddMonoidAlgebra.single (i + j) (p.normalized (faceToΛ d J (i + j))).f.val).coeff k
    rw [hval]
  have htop_zero : topAt 0 = 1 := by
    apply Indexed.ext
    intro k
    have hval : (p.normalized (faceToΛ d J 0)).f.val = (1 : G.Point K → K) := by
      rw [← p.topSection_regular (faceToΛ d J 0), map_zero, p.topSection_zero, map_one]
    change (AddMonoidAlgebra.single (0 : face d J) (p.normalized (faceToΛ d J 0)).f.val).coeff k =
      (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff k
    rw [hval]
  let invFun : AddMonoidAlgebra K (face d J) →ₐ[K] ZJ.upperFixed F :=
    AddMonoidAlgebra.lift K (ZJ.upperFixed F) (face d J)
      { toFun := fun m => ⟨topAt (Multiplicative.toAdd m), htop_fixed (Multiplicative.toAdd m)⟩
        map_one' := Subtype.ext htop_zero
        map_mul' := fun m₁ m₂ => Subtype.ext (htop_mul _ _).symm }
  have hright : ∀ q : AddMonoidAlgebra K (face d J), toFun (invFun q) = q := by
    intro q
    induction q using AddMonoidAlgebra.induction_on with
    | of i =>
      apply AddMonoidAlgebra.ext
      ext j
      rw [AddMonoidAlgebra.lift_of]
      change (topAt i).val.coeff j 1 = (AddMonoidAlgebra.single i (1 : K)).coeff j
      rw [AddMonoidAlgebra.coeff_single]
      change (AddMonoidAlgebra.single i (p.normalized (faceToΛ d J i)).f.val).coeff j 1 = _
      rw [AddMonoidAlgebra.coeff_single]
      by_cases hji : j = i
      · rw [hji, Finsupp.single_eq_same, Finsupp.single_eq_same]
        exact (p.normalized (faceToΛ d J i)).norm
      · rw [Finsupp.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji]; rfl
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | smul c p₁ ih => rw [map_smul, map_smul, ih]
  have hleft : ∀ x : ZJ.upperFixed F, invFun (toFun x) = x := by
    intro x
    apply Subtype.ext
    apply Indexed.ext
    intro i
    have hfix_i : ∀ u ∈ d.weights.upper,
        inducedAct d.weights i.val u ((cartanFaceFamily d J).component i x.val) =
        (cartanFaceFamily d J).component i x.val := by
      intro u hu
      apply Subtype.ext
      funext y
      have hx := congrArg (fun w : cartanFace d J => w.val.coeff i y) (x.property u hu)
      rwa [hZJ u x.val i y] at hx
    have hline := (p.normalized (faceToΛ d J i)).line p.big.oppositeCell
      ((cartanFaceFamily d J).component i x.val) hfix_i
    have hcoeff_eq : x.val.val.coeff i = x.val.val.coeff i 1 • (p.normalized (faceToΛ d J i)).f.val :=
      congrArg Subtype.val hline
    have hinv_coeff : ∀ (q : AddMonoidAlgebra K (face d J)),
        (invFun q).val.val.coeff i = q.coeff i • (p.normalized (faceToΛ d J i)).f.val := by
      intro q
      induction q using AddMonoidAlgebra.induction_on with
      | of j =>
        rw [AddMonoidAlgebra.lift_of]
        change (topAt j).val.coeff i = _
        change (AddMonoidAlgebra.single j (p.normalized (faceToΛ d J j)).f.val).coeff i =
          (AddMonoidAlgebra.single j (1 : K)).coeff i • (p.normalized (faceToΛ d J i)).f.val
        rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
        by_cases hij : i = j
        · rw [hij, Finsupp.single_eq_same, Finsupp.single_eq_same, one_smul]
        · rw [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij, zero_smul]
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add]
        change ((invFun p₁).val.val + (invFun p₂).val.val).coeff i = _
        rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, ih₁, ih₂, add_smul]
      | smul c p₁ ih =>
        rw [map_smul]
        change (c • (invFun p₁).val.val).coeff i = _
        rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          Finsupp.smul_apply, ih, smul_assoc]
    rw [hinv_coeff (toFun x), show (toFun x).coeff i = (ev1 x.val).coeff i from rfl,
      hev1_coeff, ← hcoeff_eq]
  let e : ZJ.upperFixed F ≃ₐ[K] AddMonoidAlgebra K (face d J) :=
    AlgEquiv.ofAlgHom toFun invFun (AlgHom.ext hright) (AlgHom.ext hleft)
  refine ⟨⟨e, fun a x => ?_⟩⟩
  have hwt_coeff : ∀ (t : TorusPoints K F.rank) (i : face d J),
      (ZJ.act (F.T.τ t) x.val).val.coeff i = (character i.val t : K) • x.val.val.coeff i := by
    intro t i
    have hfix_i : ∀ u ∈ d.weights.upper,
        inducedAct d.weights i.val u ((cartanFaceFamily d J).component i x.val) =
        (cartanFaceFamily d J).component i x.val := by
      intro u hu
      apply Subtype.ext
      funext y
      have hx := congrArg (fun w : cartanFace d J => w.val.coeff i y) (x.property u hu)
      rwa [hZJ u x.val i y] at hx
    have hline := (p.normalized (faceToΛ d J i)).line p.big.oppositeCell
      ((cartanFaceFamily d J).component i x.val) hfix_i
    have hhigh := ((p.normalized (faceToΛ d J i)).highest p.big.oppositeCell p.big.normalizes).1
    have htorus := (d.weights.mem_eig _).mp hhigh (F.T.τ t) ⟨t, rfl⟩
    funext y
    rw [hZJ (F.T.τ t) x.val i y]
    have hce : x.val.val.coeff i = x.val.val.coeff i 1 • (p.normalized (faceToΛ d J i)).f.val :=
      congrArg Subtype.val hline
    have hty : (p.normalized (faceToΛ d J i)).f.val ((F.T.τ t)⁻¹ * y) =
        (character i.val t : K) * (p.normalized (faceToΛ d J i)).f.val y := by
      have h' := congrArg (fun f : d.nabla i.val => f.val y) htorus
      change (p.normalized (faceToΛ d J i)).f.val ((F.T.τ t)⁻¹ * y) =
        F.T.χ i.val (F.T.τ t) * (p.normalized (faceToΛ d J i)).f.val y at h'
      rwa [Torus.χ_apply] at h'
    rw [hce, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hty]
    ring
  rw [d.weights.mem_eig]
  constructor
  · intro hwt i hi
    by_contra hne
    obtain ⟨t, ht⟩ := Lattice.separate (K := K) hi
    have hact := hwt (F.T.τ t) ⟨t, rfl⟩
    have hon : Representation.onPoints ZJ.rep (F.T.τ t) x.val = ZJ.act (F.T.τ t) x.val :=
      (ZJ.act_apply (F.T.τ t) x.val).symm
    rw [hon] at hact
    have h1 : (ZJ.act (F.T.τ t) x.val).val.coeff i 1 =
        (character a t : K) * x.val.val.coeff i 1 := by
      have h' := congrArg (fun w : cartanFace d J => w.val.coeff i 1) hact
      change (ZJ.act (F.T.τ t) x.val).val.coeff i 1 =
        F.T.χ a (F.T.τ t) * x.val.val.coeff i 1 at h'
      rwa [Torus.χ_apply] at h'
    have h2 : (ZJ.act (F.T.τ t) x.val).val.coeff i 1 =
        (character i.val t : K) * x.val.val.coeff i 1 := by
      rw [hwt_coeff t i]; rfl
    have hne' : x.val.val.coeff i 1 ≠ 0 := hne
    exact ht (Units.ext (mul_right_cancel₀ hne' (h2.symm.trans h1)))
  · intro hsupp
    rintro _ ⟨t, rfl⟩
    have hon : Representation.onPoints ZJ.rep (F.T.τ t) x.val = ZJ.act (F.T.τ t) x.val :=
      (ZJ.act_apply (F.T.τ t) x.val).symm
    rw [hon]
    apply Indexed.ext
    intro i
    rw [hwt_coeff t i]
    change (character i.val t : K) • x.val.val.coeff i =
      (F.T.χ a (F.T.τ t) • x.val).val.coeff i
    rw [show (F.T.χ a (F.T.τ t) • x.val).val.coeff i = (character a t : K) • x.val.val.coeff i by
      simp [Torus.χ_apply]]
    by_cases hia : i.val = a
    · rw [hia]
    · have h0 : x.val.val.coeff i 1 = 0 := hsupp i hia
      have hfix_i : ∀ u ∈ d.weights.upper,
          inducedAct d.weights i.val u ((cartanFaceFamily d J).component i x.val) =
          (cartanFaceFamily d J).component i x.val := by
        intro u hu
        apply Subtype.ext
        funext y
        have hx := congrArg (fun w : cartanFace d J => w.val.coeff i y) (x.property u hu)
        rwa [hZJ u x.val i y] at hx
      have hline := (p.normalized (faceToΛ d J i)).line p.big.oppositeCell
        ((cartanFaceFamily d J).component i x.val) hfix_i
      have hce : x.val.val.coeff i = 0 := by
        have h' := congrArg Subtype.val hline
        change x.val.val.coeff i = x.val.val.coeff i 1 • (p.normalized (faceToΛ d J i)).f.val at h'
        rw [h', h0, zero_smul]
      rw [hce, smul_zero, smul_zero]

end ImmediateConclusions

/-! ### Part 3: Partial-cell Cartier operator on `R_out = d.roots \ subsystem d J` -/

section PartialCell

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

omit [Algebra.FiniteType K A] in
/-- If `x ∈ d.inducedSpace lam` and `⟨lam, β^∨⟩ = 0` for `β ∈ d.roots`, then `x` is right-invariant
under `u_β(t)` for all `t : K` and killed by `r.E ⟨β, hβ⟩`. -/
theorem inducedSpace_right_u_fixed (r : d.RootGroups) (sep : G.separating)
    {lam β : F.P} {x : A} (hx : x ∈ d.inducedSpace lam) (hβ : β ∈ d.roots)
    (hpair : Lattice.pair lam (d.coroot β) = 0) :
    (∀ t : K, G.regularR ((r.root β hβ).plus.u t) x = x) ∧ r.E ⟨β, hβ⟩ x = 0 := by
  obtain ⟨heig, hlow⟩ := (induced_iff sep).mp hx
  let q := r.root β hβ
  have hfixed : ∀ t : K, G.regularR (q.plus.u t) x = x := by
    have hgauss : ∀ z : Kˣ, G.regularR (q.plus.u (z : K)) x =
        G.regularR q.n (G.regularR (q.plus.u (↑(z⁻¹) : K)) x) := by
      intro z
      calc
        G.regularR (q.plus.u (z : K)) x
          = G.regularR (q.plus.u (z : K) * q.minus.u (↑(z⁻¹) : K)) x := by
              rw [map_mul, mul_apply_eq_comp, hlow _ (q.negative _)]
        _ = G.regularR (q.n * q.plus.u (↑(z⁻¹) : K) * F.T.τ (cocharacter (d.coroot β) z⁻¹)) x := by
              rw [q.gauss_shift hβ]
        _ = G.regularR q.n (G.regularR (q.plus.u (↑(z⁻¹) : K)) x) := by
              rw [map_mul, mul_apply_eq_comp, heig, character_pair, neg_pair, hpair, neg_zero,
                zpow_zero, Units.val_one, one_smul, map_mul, mul_apply_eq_comp]
    intro t
    apply sep
    intro g
    let P := q.plus.path.eval (G.regularL g⁻¹ x)
    let Q := q.plus.path.eval (G.regularL (g * q.n)⁻¹ x)
    have hP : ∀ s : K, P.eval s = G.regular x (g * q.plus.u s) := fun s => by
      rw [show P = _ from rfl, ← Point.specializeAt_eval, q.plus.path_at,
        ← G.regular_apply, G.regular_left, inv_inv]
    have hQ : ∀ s : K, Q.eval s = G.regular x (g * q.n * q.plus.u s) := fun s => by
      rw [show Q = _ from rfl, ← Point.specializeAt_eval, q.plus.path_at,
        ← G.regular_apply, G.regular_left, inv_inv]
    have hrec : ∀ z : Kˣ, P.eval (z : K) = (↑(z ^ (0 : ℤ)) : K) * Q.eval (↑(z⁻¹) : K) := by
      intro z
      rw [zpow_zero, Units.val_one, one_mul, hP, hQ, ← G.regular_right, hgauss z,
        G.regular_right, G.regular_right, mul_assoc]
    have hdeg : P.natDegree = 0 := by
      by_cases hP0 : P = 0
      · rw [hP0, Polynomial.natDegree_zero]
      · have := poly_reciprocal_degree hP0 hrec
        omega
    have hconst : P.eval t = P.eval 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C, Polynomial.eval_C]
    rw [← G.regular_apply, G.regular_right, ← hP t, hconst, hP 0, q.plus.zero, mul_one,
      G.regular_apply]
  refine ⟨hfixed, ?_⟩
  apply sep
  intro g
  rw [map_zero, RootGroups.E]
  change G.regular (field G q.plus.vector x) g = 0
  rw [parameter_value sep]
  have hpoly : q.plus.path.eval (G.regularL g⁻¹ x) = Polynomial.C (G.regular x g) := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval, q.plus.path_at, ← G.regular_apply, G.regular_left, inv_inv,
      ← G.regular_right, hfixed t, Polynomial.eval_C]
  rw [hpoly, Polynomial.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]

section FixedFace

variable (J : Finset F.P) (hJ : OppositionStable d J)

/-- Positive roots outside `subsystem d J`. -/
def outRoots (d : F.Data) (J : Finset F.P) : Finset F.P :=
  d.roots \ subsystem d J

def outLift (d : F.Data) (J : Finset F.P) (i : outRoots d J) : d.roots :=
  ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩

def inLift (d : F.Data) (J : Finset F.P) (i : subsystem d J) : d.roots :=
  ⟨i.val, subsystem_subset d J i.property⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
@[simp] theorem outLift_val (d : F.Data) (J : Finset F.P) (i : outRoots d J) :
    (outLift d J i).val = i.val := rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
@[simp] theorem inLift_val (d : F.Data) (J : Finset F.P) (i : subsystem d J) :
    (inLift d J i).val = i.val := rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem outLift_injective (d : F.Data) (J : Finset F.P) : Function.Injective (outLift d J) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : d.roots → F.P) h)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem inLift_injective (d : F.Data) (J : Finset F.P) : Function.Injective (inLift d J) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : d.roots → F.P) h)

/-- Ordered listing of `outRoots d J` as elements of `d.roots`. -/
def outList (d : F.Data) (J : Finset F.P) : List ↥d.roots :=
  (Finset.univ : Finset ↥(outRoots d J)).toList.map (outLift d J)

/-- Ordered listing of `subsystem d J` as elements of `d.roots`. -/
def inList (d : F.Data) (J : Finset F.P) : List ↥d.roots :=
  (Finset.univ : Finset ↥(subsystem d J)).toList.map (inLift d J)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem outList_inList_nodup (d : F.Data) (J : Finset F.P) :
    (outList d J ++ inList d J).Nodup := by
  classical
  refine List.nodup_append'.mpr ⟨(Finset.nodup_toList _).map (outLift_injective d J),
    (Finset.nodup_toList _).map (inLift_injective d J), ?_⟩
  rw [List.disjoint_left]
  intro a ha hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, heq⟩ := List.mem_map.mp hb
  have hval : i.val = j.val := congrArg Subtype.val heq.symm
  exact (Finset.mem_sdiff.mp i.property).2 (hval ▸ j.property)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem outList_inList_toFinset (d : F.Data) (J : Finset F.P) :
    (outList d J ++ inList d J).toFinset = Finset.univ := by
  classical
  ext a
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true]
  by_cases ha : a.val ∈ subsystem d J
  · refine Or.inr (List.mem_map.mpr ⟨⟨a.val, ha⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  · refine Or.inl (List.mem_map.mpr ⟨⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩,
      Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)

/-- Extend a coordinate tuple on `outRoots d J` by zero on `subsystem d J`. -/
def extendOut (d : F.Data) (J : Finset F.P) {R : Type} [Zero R] (z : ↥(outRoots d J) → R)
    (i : d.roots) : R :=
  if hi : i.val ∈ outRoots d J then z ⟨i.val, hi⟩ else 0

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
@[simp] theorem extendOut_lift (d : F.Data) (J : Finset F.P) {R : Type} [Zero R]
    (z : ↥(outRoots d J) → R) (j : outRoots d J) :
    extendOut d J z (outLift d J j) = z j := by
  unfold extendOut
  rw [dite_eq_left (by simp only [outLift_val]; exact j.property)]
  rfl

/-- Ordered product of positive root parameters over `outRoots d J`. -/
def partialWord (r : d.RootGroups) (J : Finset F.P) (z : ↥(outRoots d J) → K) : G.Point K :=
  r.factors (outList d J) (extendOut d J z)

/-- Polynomial restriction map onto the partial cell `U^J` (`outRoots d J`). -/
def partialChart (r : d.RootGroups) (J : Finset F.P) : A →ₐ[K] Poly ↥(outRoots d J) K :=
  (r.universal (outList d J) (extendOut d J X)).eval

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem partialChart_at (r : d.RootGroups) (J : Finset F.P) (x : A) (z : ↥(outRoots d J) → K) :
    aeval z (partialChart r J x) = G.regular x (partialWord r J z) := by
  rw [partialChart, ← Point.extend_eval, r.universal_at]
  apply congrArg (fun g : G.Point K => G.regular x g)
  apply r.factors_congr
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  change aeval z (extendOut d J X (outLift d J j)) = extendOut d J z (outLift d J j)
  rw [extendOut_lift, extendOut_lift, aeval_X]

theorem partialWord_mem_upper (r : d.RootGroups) (h : r.RootSpaces) (J : Finset F.P)
    (z : ↥(outRoots d J) → K) : partialWord r J z ∈ F.U := by
  have aux : ∀ l : List ↥d.roots, ∀ w : ↥d.roots → K, r.factors l w ∈ F.U := by
    intro l w
    induction l with
    | nil => exact unipotents_one F.plus
    | cons i l ih => exact h.upper_mul _ ((r.root i.val i.property).positive (w i)) _ ih
  exact aux (outList d J) (extendOut d J z)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem partialWord_torus (r : d.RootGroups) (J : Finset F.P) (t : TorusPoints K F.rank)
    (z : ↥(outRoots d J) → K) :
    partialWord r J (Polar.act (fun i : outRoots d J => i.val) t z) =
      F.T.τ t * partialWord r J z * (F.T.τ t)⁻¹ := by
  change _ = MulAut.conj (F.T.τ t) _
  rw [partialWord, partialWord, RootGroups.factors, RootGroups.factors, map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  simp only [Function.comp_apply, MulAut.conj_apply, extendOut_lift]
  exact ((r.root j.val (outLift d J j).property).plus.scales t (z j)).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem partialWord_axis (r : d.RootGroups) (J : Finset F.P) (i : outRoots d J) :
    partialWord r J (Polar.axis K i) = (r.root i.val (outLift d J i).property).plus.u 1 := by
  have hnd : (outList d J).Nodup := (Finset.nodup_toList _).map (outLift_injective d J)
  have hmem : outLift d J i ∈ outList d J :=
    List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩
  have heq : r.factors (outList d J) (extendOut d J (Polar.axis K i)) =
      r.factors (outList d J) (Polar.axis K (outLift d J i)) := by
    apply r.factors_congr
    intro j hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    have h1 : extendOut d J (Polar.axis K i) (outLift d J k) = Polar.axis K i k := by
      unfold extendOut
      rw [dite_eq_left (by simp only [outLift_val]; exact k.property)]
      rfl
    rw [h1]
    simp only [Polar.axis]
    by_cases hki : k = i
    · rw [ite_eq_left hki, ite_eq_left (congrArg (outLift d J) hki)]
    · have hki' : outLift d J k ≠ outLift d J i := fun h => hki (outLift_injective d J h)
      rw [ite_eq_right hki, ite_eq_right hki']
  rw [partialWord, heq]
  exact r.factors_axis (outLift d J i) (outList d J) hnd hmem

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem partialWord_update (r : d.RootGroups) (J : Finset F.P) (i : outRoots d J) (t : K) :
    partialWord r J (Function.update 0 i t) = (r.root i.val (outLift d J i).property).plus.u t := by
  have hnd : (outList d J).Nodup := (Finset.nodup_toList _).map (outLift_injective d J)
  have hmem : outLift d J i ∈ outList d J :=
    List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩
  have aux : ∀ l : List ↥d.roots, outLift d J i ∈ l → l.Nodup →
      r.factors l (extendOut d J (Function.update 0 i t)) =
      (r.root (outLift d J i).val (outLift d J i).property).plus.u t := by
    intro l hi hl
    induction l with
    | nil => contradiction
    | cons a l ih =>
      obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hl
      rw [RootGroups.factors, List.map_cons, List.prod_cons]
      by_cases ha : a = outLift d J i
      · subst a
        have h1 : extendOut d J (Function.update 0 i t) (outLift d J i) = t := by
          rw [extendOut_lift]
          exact Function.update_self (a := i) (v := t) (f := (0 : ↥(outRoots d J) → K))
        rw [h1, mul_eq_left]
        apply List.prod_eq_one
        rintro _ hb
        obtain ⟨b, hbl, rfl⟩ := List.mem_map.mp hb
        have hbi : b ≠ outLift d J i := fun e => hn (e ▸ hbl)
        have h0 : extendOut d J (Function.update 0 i t) b = 0 := by
          unfold extendOut
          split
          · next hmem' =>
              have hne : (⟨b.val, hmem'⟩ : outRoots d J) ≠ i := fun e =>
                hbi (Subtype.ext (congrArg (Subtype.val : outRoots d J → F.P) e))
              exact Function.update_of_ne hne _ _
          · rfl
        rw [h0, Parameter.zero]
      · have h0 : extendOut d J (Function.update 0 i t) a = 0 := by
          unfold extendOut
          split
          · next hmem' =>
              have hne : (⟨a.val, hmem'⟩ : outRoots d J) ≠ i := fun e =>
                ha (Subtype.ext (congrArg (Subtype.val : outRoots d J → F.P) e))
              exact Function.update_of_ne hne _ _
          · rfl
        rw [h0, Parameter.zero, one_mul]
        exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm ha)) hnd'
  exact aux (outList d J) hmem hnd

/-- Partial chart is injective on `d.inducedSpace lam` whenever `∀ α ∈ J, ⟨lam, α^∨⟩ = 0`. -/
theorem partialChart_detect [IsDomain A] (r : d.RootGroups) (h : r.RootSpaces)
    (hc : F.T.SelfCentralizing) (sep : G.separating) (hJsub : J ⊆ d.roots)
    {lam : F.P} {x : A} (hx : x ∈ d.inducedSpace lam)
    (hlam : ∀ α ∈ J, Lattice.pair lam (d.coroot α) = 0)
    (hz : partialChart r J x = 0) : x = 0 := by
  have hcurve : ∀ c : ↥d.roots → K,
      HasVelocity (fun t => r.factors (outList d J ++ inList d J) (fun i => c i * t))
        (r.upperLinear c) := by
    intro c
    have h1 := r.upper_curve_list c (outList d J ++ inList d J)
    rwa [← List.sum_toFinset _ (outList_inList_nodup d J), outList_inList_toFinset] at h1
  have hall : G.AllDirections {g | ∃ (z : ↥d.roots → K), ∃ t ∈ F.T.τ.range, ∃ v ∈ F.Uminus,
      r.factors (outList d J ++ inList d J) z * t * v = g} := by
    intro v
    obtain ⟨S, w, hw, he⟩ := F.T.ad_expansion v
    have hm : v ∈ h.wordDirections := by
      rw [← he]
      exact h.wordDirections.sum_mem fun i hi => h.weight_word hc (hw i hi).1 (hw i hi).2
    obtain ⟨c, y, z, ⟨_, hy, hg⟩, ⟨_, hz', hk⟩, rfl⟩ := hm
    exact ⟨_, ((hcurve c).mul hy).mul hz', fun t =>
      ⟨fun i => c i * t, _, hg t, _, hk t, rfl⟩⟩
  apply hall.dense
  rintro _ ⟨z, t, ht, v, hv, rfl⟩
  have hmul : r.factors (outList d J ++ inList d J) z =
      r.factors (outList d J) z * r.factors (inList d J) z := by
    rw [RootGroups.factors, RootGroups.factors, RootGroups.factors, List.map_append, List.prod_append]
  have he := d.mem_inducedSpace.mp hx
  have hv' := he.2.1 (r.factors (outList d J ++ inList d J) z * t) v⁻¹ (unipotents_inv hv)
  have ht' := he.2.2 (r.factors (outList d J ++ inList d J) z) t⁻¹ (F.T.τ.range.inv_mem ht)
  rw [inv_inv] at hv' ht'
  rw [← G.regular_apply, hv', ht', hmul]
  have hfix_in : ∀ (l : List ↥(subsystem d J)),
      G.regularR (r.factors (l.map (inLift d J)) z) x = x := by
    intro l
    induction l with
    | nil => simp [RootGroups.factors]
    | cons j l ih =>
      rw [List.map_cons, RootGroups.factors, List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp]
      change G.regularR ((r.root j.val (inLift d J j).property).plus.u _)
        (G.regularR (r.factors (l.map (inLift d J)) z) x) = x
      rw [ih]
      exact (inducedSpace_right_u_fixed r sep hx (inLift d J j).property
        (pair_eq_zero_of_mem_subsystem hJsub hlam j.property)).1 _
  have hdrop : G.regular x (r.factors (outList d J) z * r.factors (inList d J) z) =
      G.regular x (r.factors (outList d J) z) := by
    rw [← G.regular_right, show inList d J = Finset.univ.toList.map (inLift d J) from rfl, hfix_in]
  rw [hdrop]
  have hout : r.factors (outList d J) z = partialWord r J (fun i => z (outLift d J i)) := by
    rw [partialWord]
    apply r.factors_congr
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    unfold extendOut
    rw [dite_eq_left (by simp only [outLift_val]; exact i.property)]
    rfl
  rw [hout, ← partialChart_at, hz, map_zero, mul_zero]

theorem partialChart_injective [IsDomain A] (r : d.RootGroups) (h : r.RootSpaces)
    (hc : F.T.SelfCentralizing) (sep : G.separating) (hJsub : J ⊆ d.roots)
    {lam : F.P} {x y : A} (hx : x ∈ d.inducedSpace lam) (hy : y ∈ d.inducedSpace lam)
    (hlam : ∀ α ∈ J, Lattice.pair lam (d.coroot α) = 0)
    (heq : partialChart r J x = partialChart r J y) : x = y :=
  sub_eq_zero.mp (partialChart_detect J r h hc sep hJsub ((d.inducedSpace lam).sub_mem hx hy) hlam
    (by rw [map_sub, heq, sub_self]))

/-- Out-root and in-root differential operators and their top products. -/
def E_out (r : d.RootGroups) (J : Finset F.P) (i : outRoots d J) : Module.End K A :=
  r.E (outLift d J i)

def E_in (r : d.RootGroups) (J : Finset F.P) (i : subsystem d J) : Module.End K A :=
  r.E (inLift d J i)

def traceOpOut (r : d.RootGroups) (J : Finset F.P) : Module.End K A :=
  word (E_out r J) Finset.univ.toList

def traceOpIn (r : d.RootGroups) (J : Finset F.P) : Module.End K A :=
  word (E_in r J) Finset.univ.toList

omit [Algebra.FiniteType K A] in
theorem traceOpOut_eq_P (r : d.RootGroups) (J : Finset F.P) :
    traceOpOut r J = r.P (outList d J) := by
  rw [traceOpOut, word, RootGroups.P, outList, List.map_map]
  rfl

omit [Algebra.FiniteType K A] in
theorem traceOpIn_eq_P (r : d.RootGroups) (J : Finset F.P) :
    traceOpIn r J = r.P (inList d J) := by
  rw [traceOpIn, word, RootGroups.P, inList, List.map_map]
  rfl

theorem traceOpOut_comp_traceOpIn (r : d.RootGroups) (h : r.RootSpaces) (J : Finset F.P) :
    traceOpOut r J * traceOpIn r J = r.traceOp := by
  rw [traceOpOut_eq_P, traceOpIn_eq_P, RootGroups.P, RootGroups.P, ← List.prod_append,
    ← List.map_append]
  exact h.trace_order (outList_inList_nodup d J) (outList_inList_toFinset d J)

theorem relationsOut (r : d.RootGroups) (h : r.RootSpaces) (hJsub : J ⊆ simpleRoots d.roots) :
    Relations K (E_out r J) (fun i : outRoots d J => d.height i.val) where
  pos i := h.support.positive _ (outLift d J i).property
  square i := r.E_square (outLift d J i)
  exchange i j := by
    rw [E_out, E_out, r.E_commutator]
    by_cases hz : G.model.ad (r.rootE (outLift d J i)) (r.rootE (outLift d J j)) = 0
    · exact Or.inl (by rw [hz, map_zero])
    have hw := (r.E_weight (outLift d J i)).ad (r.E_weight (outLift d J j))
    simp only [outLift_val] at hw
    have he := d.height_add i.val j.val
    obtain ⟨k, c, hk, hc⟩ := h.positive_vector hw hz (by
      rw [he]
      exact add_pos (h.support.positive _ (outLift d J i).property)
        (h.support.positive _ (outLift d J j).property))
    have hk_out : k.val ∈ outRoots d J := by
      have : i.val + j.val ∈ d.roots := hk ▸ k.property
      have hmem := sdiff_add_mem_sdiff h.support hJsub i.property (outLift d J j).property this
      exact hk ▸ hmem
    refine Or.inr ⟨⟨k.val, hk_out⟩, c, by rw [hk, he], ?_⟩
    rw [hc, map_smul]; rfl

theorem relationsIn (r : d.RootGroups) (h : r.RootSpaces) :
    Relations K (E_in r J) (fun i : subsystem d J => d.height i.val) where
  pos i := h.support.positive _ (inLift d J i).property
  square i := r.E_square (inLift d J i)
  exchange i j := by
    rw [E_in, E_in, r.E_commutator]
    by_cases hz : G.model.ad (r.rootE (inLift d J i)) (r.rootE (inLift d J j)) = 0
    · exact Or.inl (by rw [hz, map_zero])
    have hw := (r.E_weight (inLift d J i)).ad (r.E_weight (inLift d J j))
    simp only [inLift_val] at hw
    have he := d.height_add i.val j.val
    obtain ⟨k, c, hk, hc⟩ := h.positive_vector hw hz (by
      rw [he]
      exact add_pos (h.support.positive _ (inLift d J i).property)
        (h.support.positive _ (inLift d J j).property))
    have hk_in : k.val ∈ subsystem d J := by
      refine mem_subsystem.mpr ⟨k.property, ?_⟩
      rw [hk]
      exact AddSubmonoid.add_mem _ (mem_subsystem.mp i.property).2 (mem_subsystem.mp j.property).2
    refine Or.inr ⟨⟨k.val, hk_in⟩, c, by rw [hk, he], ?_⟩
    rw [hc, map_smul]; rfl

/-- `E_in j` kills `traceOpOut r J x` whenever `E_in j x = 0`. -/
theorem traceOut_kills_in (r : d.RootGroups) (h : r.RootSpaces) (hJsub : J ⊆ simpleRoots d.roots)
    {x : A} (hx : ∀ j : subsystem d J, E_in r J j x = 0) (j : subsystem d J) :
    E_in r J j (traceOpOut r J x) = 0 := by
  have h2a : ∀ z : A, z + z = 0 := fun z => by
    rw [← one_smul K z, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  let hgtOut : ↥(outRoots d J) → ℤ := fun i => d.height i.val
  have hrel := relationsOut J r h hJsub
  -- Direct clean version: E_in j (word l y) is in the submodule spanned by words of weight > wt l
  let highSpan (n : ℤ) (y : A) : Submodule K A :=
    Submodule.span K {z | ∃ l' : List ↥(outRoots d J), n < wt hgtOut l' ∧ z = word (E_out r J) l' y}
  have hhigh_step : ∀ (n : ℤ) (i : outRoots d J) (y : A) {z : A},
      z ∈ highSpan n y → E_out r J i z ∈ highSpan (hgtOut i + n) y := by
    intro n i y z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l', hl', rfl⟩ := hw
      exact Submodule.subset_span ⟨i :: l', by rw [wt_cons]; omega, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  have hmem_high : ∀ (l : List ↥(outRoots d J)),
      E_in r J j (word (E_out r J) l x) ∈ highSpan (wt hgtOut l) x := by
    intro l
    induction l with
    | nil =>
      change E_in r J j x ∈ _
      rw [hx j]
      exact Submodule.zero_mem _
    | cons i l ih =>
      change E_in r J j (E_out r J i (word (E_out r J) l x)) ∈ highSpan (wt hgtOut (i :: l)) x
      have hbr : field G (G.model.ad (r.rootE (inLift d J j)) (r.rootE (outLift d J i)))
            (word (E_out r J) l x) =
          E_in r J j (E_out r J i (word (E_out r J) l x)) +
            E_out r J i (E_in r J j (word (E_out r J) l x)) :=
        bracket (r.rootE (inLift d J j)) (r.rootE (outLift d J i)) (word (E_out r J) l x)
      have heq : E_in r J j (E_out r J i (word (E_out r J) l x)) =
          field G (G.model.ad (r.rootE (inLift d J j)) (r.rootE (outLift d J i)))
            (word (E_out r J) l x) +
          E_out r J i (E_in r J j (word (E_out r J) l x)) := by
        have h1 : field G (G.model.ad (r.rootE (inLift d J j)) (r.rootE (outLift d J i)))
            (word (E_out r J) l x) +
            E_out r J i (E_in r J j (word (E_out r J) l x)) =
          E_in r J j (E_out r J i (word (E_out r J) l x)) +
            (E_out r J i (E_in r J j (word (E_out r J) l x)) +
            E_out r J i (E_in r J j (word (E_out r J) l x))) := by
          rw [hbr, add_assoc]
        rw [h2a, add_zero] at h1
        exact h1.symm
      rw [heq, wt_cons]
      refine Submodule.add_mem _ ?_ (hhigh_step _ i x ih)
      by_cases had : G.model.ad (r.rootE (inLift d J j)) (r.rootE (outLift d J i)) = 0
      · rw [had, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
      have hw := (r.E_weight (inLift d J j)).ad (r.E_weight (outLift d J i))
      simp only [inLift_val, outLift_val] at hw
      have hsum : d.height (j.val + i.val) = d.height j.val + d.height i.val := d.height_add _ _
      obtain ⟨k, c, hk, hc⟩ := h.positive_vector hw had (by
        rw [hsum]; exact add_pos (h.support.positive _ (inLift d J j).property)
          (h.support.positive _ (outLift d J i).property))
      have hk_out : k.val ∈ outRoots d J := by
        have hpos_sum : i.val + j.val ∈ d.roots := by rw [add_comm, ← hk]; exact k.property
        have hmem := sdiff_add_mem_sdiff h.support hJsub i.property (inLift d J j).property hpos_sum
        change i.val + j.val ∈ outRoots d J at hmem
        rwa [add_comm, ← hk] at hmem
      rw [hc, map_smul, LinearMap.smul_apply]
      refine Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨k.val, hk_out⟩ :: l, ?_, rfl⟩)
      rw [wt_cons]
      have hjpos : 0 < d.height j.val := h.support.positive _ (inLift d J j).property
      have hkgt : hgtOut ⟨k.val, hk_out⟩ = d.height j.val + hgtOut i := by
        change d.height k.val = _; rw [hk, hsum]
      omega
  have hkill_high : highSpan (wt hgtOut (Finset.univ : Finset ↥(outRoots d J)).toList) x = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    rintro z ⟨l', hl', rfl⟩
    rw [wt_list] at hl'
    change word (E_out r J) l' x ∈ (⊥ : Submodule K A)
    rw [Submodule.mem_bot, hrel.overweight l' hl', LinearMap.zero_apply]
  have hm := hmem_high Finset.univ.toList
  rw [hkill_high, Submodule.mem_bot] at hm
  exact hm

/-- `partialChart (traceOpOut r J x) = cartier K ↥(outRoots d J) (partialChart r J x) ^ 2`. -/
theorem traceOut_on_chart (r : d.RootGroups) (h : r.RootSpaces) (sep : G.separating)
    (hJsub : J ⊆ simpleRoots d.roots) (x : A) :
    partialChart r J (traceOpOut r J x) = cartier K ↥(outRoots d J) (partialChart r J x) ^ 2 := by
  classical
  let hgtOut : ↥(outRoots d J) → ℤ := fun i => d.height i.val
  have hrel := relationsOut J r h hJsub
  let factorsOut (l : List ↥(outRoots d J)) (z : ↥(outRoots d J) → K) : G.Point K :=
    (l.map fun i => (r.root i.val (outLift d J i).property).plus.u (z i)).prod
  have hfactorsOut_eq : ∀ z, factorsOut Finset.univ.toList z = partialWord r J z := by
    intro z
    rw [partialWord, RootGroups.factors, outList, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    have h1 : extendOut d J z (outLift d J i) = z i := by
      unfold extendOut
      rw [dite_eq_left (by simp only [outLift_val]; exact i.property)]
      rfl
    simp only [Function.comp_apply, outLift_val, h1]
  let shiftedOut (w : ↥(outRoots d J) → K) (l : List ↥(outRoots d J)) : Module.End K A :=
    (l.map fun i => G.regularR ((r.root i.val (outLift d J i).property).plus.u (w i)) * E_out r J i).prod
  -- Step 1: showsOn + mixed_value on outRoots
  let showsOut (l : List ↥(outRoots d J)) (w : ↥(outRoots d J) → K)
      (p : Poly ↥(outRoots d J) K) (y : A) : Prop :=
    ∀ z : ↥(outRoots d J) → K, (∀ j ∉ l, z j = w j) → aeval z p = G.regular y (factorsOut l z)
  have hsnoc : ∀ (l : List ↥(outRoots d J)) (i : outRoots d J), i ∉ l →
      ∀ (w : ↥(outRoots d J) → K) (p : Poly ↥(outRoots d J) K) (y : A),
      showsOut (l ++ [i]) w p y →
      showsOut l w (pderiv i p)
        (G.regularR ((r.root i.val (outLift d J i).property).plus.u (w i)) (E_out r J i y)) := by
    intro l i hi w p y hp z hz
    obtain ⟨q, hq, hd⟩ := axis_derivative p z i
    let g := factorsOut l z * (r.root i.val (outLift d J i).property).plus.u (z i)
    have hax : ∀ t : K, factorsOut (l ++ [i]) (Function.update z i (z i + t)) =
        g * (r.root i.val (outLift d J i).property).plus.u t := by
      intro t
      have he : factorsOut l (Function.update z i (z i + t)) = factorsOut l z := by
        refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        rw [Function.update_of_ne hji]
      simp only [factorsOut, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Function.update_self, Parameter.add, ← mul_assoc]
      exact congrArg (fun a => a * (r.root i.val (outLift d J i).property).plus.u (z i) *
        (r.root i.val (outLift d J i).property).plus.u t) he
    have he : q = (r.root i.val (outLift d J i).property).plus.path.eval (G.regularL g⁻¹ y) := by
      apply Polynomial.funext
      intro t
      rw [hq, hp _ (by
        intro j hj
        have hji : j ≠ i := fun e => hj (e.symm ▸ List.mem_append_right _ (List.mem_singleton_self i))
        rw [Function.update_of_ne hji, hz _ (fun h' => hj (List.mem_append_left _ h'))]),
        hax t, ← Point.specializeAt_eval, Parameter.path_at, ← G.regular_apply, regular_left, inv_inv]
    have hcw : (r.root i.val (outLift d J i).property).plus.u (w i) =
        (r.root i.val (outLift d J i).property).plus.u (z i) := congrArg _ (hz _ hi).symm
    rw [← hd, he, regular_right, hcw, E_out, RootGroups.E, parameter_value sep]
    rfl
  have hmixed : ∀ (l : List ↥(outRoots d J)), l.Nodup →
      ∀ (w : ↥(outRoots d J) → K) (p : Poly ↥(outRoots d J) K) (y : A),
      showsOut l w p y → aeval w (mixed l p) = G.regular (shiftedOut w l y) 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ w p y hp; exact hp w (fun _ _ => rfl)
    | append_singleton l i ih =>
      intro hl w p y hp
      obtain ⟨hl', _, hd⟩ := List.nodup_append'.mp hl
      rw [mixed_snoc, ih hl' w _ _ (hsnoc l i (List.disjoint_singleton.mp hd) w p y hp)]
      simp only [shiftedOut, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      rfl
  have hshifted_val : ∀ z : ↥(outRoots d J) → K,
      aeval z (cartier K ↥(outRoots d J) (partialChart r J x) ^ 2) =
      G.regular (shiftedOut z Finset.univ.toList x) 1 := by
    intro z
    rw [← mixed_cartier (Finset.nodup_toList Finset.univ) (Finset.toList_toFinset _)]
    exact hmixed _ (Finset.nodup_toList _) z _ _ (fun u _ => by
      rw [hfactorsOut_eq]; exact partialChart_at r J x u)
  -- Step 2: move shiftedOut to regularR (partialWord) (traceOpOut)
  let BoundOut (y : A) (n : ℤ) : Prop :=
    ∀ l : List ↥(outRoots d J), n < wt hgtOut l → word (E_out r J) l y = 0
  have hP_snoc : ∀ (l : List ↥(outRoots d J)) (i : outRoots d J) (y : A),
      word (E_out r J) (l ++ [i]) y = word (E_out r J) l (E_out r J i y) := fun l i y => by
    rw [word_append, show word (E_out r J) [i] = E_out r J i from List.prod_singleton]; rfl
  have hwt_snoc : ∀ (l : List ↥(outRoots d J)) (i : outRoots d J),
      wt hgtOut (l ++ [i]) = wt hgtOut l + hgtOut i := fun l i => by
    rw [wt_append, wt_cons, show wt hgtOut [] = 0 from rfl, add_zero]
  have hbound_step : ∀ {y : A} {n : ℤ} {i j : outRoots d J},
      BoundOut y (n + hgtOut i) → hgtOut i ≤ hgtOut j → BoundOut (E_out r J j y) n := by
    intro y n i j hy hij l hl
    rw [← hP_snoc]; exact hy (l ++ [j]) (by rw [hwt_snoc]; omega)
  -- Cleanly state hpass with ha_root : a ∈ d.roots so i.val + m • a ∈ outRoots d J!
  have hpass' : ∀ {a : F.P} (ha_root : a ∈ d.roots) (q : F.Parameter a) (t : K)
      (l : List ↥(outRoots d J)) {y : A}, BoundOut y (wt hgtOut l) →
      word (E_out r J) l (G.regularR (q.u t) y) = G.regularR (q.u t) (word (E_out r J) l y) := by
    intro a ha_root q t l
    have ha : 0 < d.height a := h.support.positive a ha_root
    induction l using List.reverseRecOn with
    | nil => intro _ _; rfl
    | append_singleton l i ih =>
      intro y hy
      rw [hwt_snoc] at hy
      obtain ⟨N, hN, he⟩ := q.expansion (r.rootE (outLift d J i))
      rw [hP_snoc, hP_snoc, E_out, r.E_pass, he, map_sum, LinearMap.sum_apply, map_sum, map_sum]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < N))]
      · rw [pow_zero, one_smul, q.term_zero]
        exact ih (hbound_step hy le_rfl)
      · intro m _ hm
        have hw := q.term_weight (r.E_weight (outLift d J i)) m
        simp only [outLift_val] at hw
        by_cases hz : q.term (r.rootE (outLift d J i)) m = 0
        · rw [hz, smul_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero]
        have hma : 0 < d.height ((m : ℤ) • a) := by
          change 0 < Lattice.pair ((m : ℤ) • a) d.twiceRho
          rw [smul_pair]; exact mul_pos (by omega) ha
        have ht : hgtOut i < d.height (i.val + (m : ℤ) • a) := by
          rw [d.height_add]; exact lt_add_of_pos_right _ hma
        obtain ⟨k, c, hk, hk'⟩ := h.positive_vector hw hz ((hrel.pos i).trans ht)
        have hk_out : k.val ∈ outRoots d J := by
          refine Finset.mem_sdiff.mpr ⟨k.property, fun hsub => ?_⟩
          have hicl : i.val ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
            rw [← h.support.positive.simple_closure (Finset.Subset.refl _)]
            exact AddSubmonoid.subset_closure (outLift d J i).property
          have hacl : a ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
            rw [← h.support.positive.simple_closure (Finset.Subset.refl _)]
            exact AddSubmonoid.subset_closure ha_root
          obtain ⟨ci, hci⟩ := exists_nat_combo_of_mem_closure hicl
          obtain ⟨ca, hca⟩ := exists_nat_combo_of_mem_closure hacl
          obtain ⟨ck, hck⟩ := exists_nat_combo_of_mem_closure (mem_subsystem.mp hsub).2
          obtain ⟨α, hα, hαpos⟩ := exists_pos_coeff_outside hJsub hci i.property
          have hsum : ∑ θ ∈ simpleRoots d.roots, ((ci θ + m * ca θ : ℕ) : ℤ) • θ =
              ∑ θ ∈ simpleRoots d.roots, (if θ ∈ J then (ck θ : ℤ) else 0) • θ := by
            have h1 : ∑ θ ∈ simpleRoots d.roots, ((ci θ + m * ca θ : ℕ) : ℤ) • θ = k.val := by
              rw [hk, ← hci, ← hca, Finset.smul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun θ _ => by
                simp only [Nat.cast_add, Nat.cast_mul, add_smul, mul_smul, natCast_zsmul]
            rw [h1, ← hck, ← Finset.sum_subset hJsub (fun θ _ hθ => by simp [hθ])]
            exact (Finset.sum_congr rfl fun θ hθ => by simp [hθ]).symm
          have huniq := simpleRoots_coords_unique h.support hsum α (Finset.mem_sdiff.mp hα).1
          rw [ite_eq_right (Finset.mem_sdiff.mp hα).2] at huniq
          omega
        let j : outRoots d J := ⟨k.val, hk_out⟩
        have hgt' : hgtOut i < hgtOut j := by change hgtOut i < d.height k.val; rw [hk]; exact ht
        have hv := hy (l ++ [j]) (by rw [hwt_snoc]; omega)
        rw [hP_snoc] at hv
        rw [hk', smul_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul]
        change _ • word (E_out r J) l (G.regularR (q.u t) (E_out r J j y)) = 0
        rw [ih (hbound_step hy hgt'.le), hv, map_zero, smul_zero]
  have hmove : ∀ (w : ↥(outRoots d J) → K) (y : A) (l m : List ↥(outRoots d J)),
      ∑ i : outRoots d J, hgtOut i ≤ wt hgtOut (l ++ m) →
      word (E_out r J) l (shiftedOut w m y) =
      G.regularR (factorsOut m w) (word (E_out r J) (l ++ m) y) := by
    intro w y l m
    induction m generalizing l with
    | nil =>
      intro _
      rw [List.append_nil]
      change word (E_out r J) l y = G.regularR 1 (word (E_out r J) l y)
      rw [map_one, one_apply_eq_self]
    | cons i m ih =>
      intro hw
      have hb : BoundOut (E_out r J i (shiftedOut w m y)) (wt hgtOut l) := by
        intro l' hl'
        have hgt' : ∑ j : outRoots d J, hgtOut j < wt hgtOut ((l' ++ [i]) ++ m) := by
          rw [wt_append, hwt_snoc]
          rw [wt_append, wt_cons] at hw
          omega
        rw [← hP_snoc, ih _ hgt'.le, hrel.overweight _ hgt', LinearMap.zero_apply, map_zero]
      have hw' : ∑ j : outRoots d J, hgtOut j ≤ wt hgtOut ((l ++ [i]) ++ m) := by
        rw [List.append_assoc, List.singleton_append]; exact hw
      change word (E_out r J) l
        (G.regularR ((r.root (outLift d J i).val (outLift d J i).property).plus.u (w i))
          (E_out r J i (shiftedOut w m y))) =
        G.regularR ((r.root (outLift d J i).val (outLift d J i).property).plus.u (w i) * factorsOut m w) _
      rw [hpass' (outLift d J i).property _ _ _ hb, ← hP_snoc, ih _ hw',
        List.append_assoc, List.singleton_append, map_mul, mul_apply_eq_comp]
  apply Polar.polynomial_ext
  intro z
  have hm : shiftedOut z Finset.univ.toList x =
      G.regularR (partialWord r J z) (traceOpOut r J x) := by
    rw [← hfactorsOut_eq z]
    exact hmove z x [] Finset.univ.toList (by rw [List.nil_append, wt_list])
  rw [hshifted_val z, hm, regular_right, one_mul, partialChart_at]

/-- Trace descent on the partial cell: if `λ ∈ faceLattice d J` and
`x ∈ d.inducedSpace (deltaFace d J + (λ + λ))`, then `∃ y ∈ d.inducedSpace λ, y^2 = traceOpOut r J x`. -/
theorem traceOut_root (r : d.RootGroups) (h : r.RootSpaces) (hc : F.T.SelfCentralizing)
    (sep : G.separating) (s : G.Smooth) (hr : d.NoDouble) (o : d.Opposes)
    (hJ : OppositionStable d J) {lam : F.P} (hlam : lam ∈ faceLattice d J) {x : A}
    (hx : x ∈ d.inducedSpace (deltaFace d J + (lam + lam))) :
    ∃ y ∈ d.inducedSpace lam, y ^ 2 = traceOpOut r J x := by
  classical
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  have hδ := (deltaFace_mem_face h.support hr o hJ).1
  have hrel := relationsOut J r h hJ.1
  have hx_zero : ∀ α ∈ J, Lattice.pair (deltaFace d J + (lam + lam)) (d.coroot α) = 0 := fun α hα => by
    rw [add_pair, add_pair, hδ.2 α hα, hlam.2 α hα]; omega
  have hEin_kill : ∀ j : subsystem d J, E_in r J j x = 0 := fun j =>
    (inducedSpace_right_u_fixed r sep hx (inLift d J j).property
      (pair_eq_zero_of_mem_subsystem hJroot hx_zero j.property)).2
  -- Cyclic submodule under E_out
  have hcyc_init : ∀ v : G.lie, field G v x ∈ cyclic (E_out r J) x := by
    intro v
    obtain ⟨he, hl⟩ := (induced_iff sep).mp hx
    apply h.lie_cases hc ((field G).flip x) _ _ _ _ v
    · intro t ht
      change field G t x ∈ _
      rw [he.tangent sep ht]
      exact Submodule.smul_mem _ _ (cyclic_self _ _)
    · intro b hb
      by_cases hbS : b ∈ subsystem d J
      · change E_in r J ⟨b, hbS⟩ x ∈ _
        rw [hEin_kill ⟨b, hbS⟩]
        exact Submodule.zero_mem _
      · exact cyclic_step (cyclic_self (E_out r J) x) ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbS⟩⟩
    · intro b hb
      change field G (r.root b hb).minus.vector x ∈ _
      rw [hl.kills sep]
      exact Submodule.zero_mem _
  have hcyc_word : ∀ (l : List ↥(outRoots d J)) (v : G.lie),
      field G v (word (E_out r J) l x) ∈ cyclic (E_out r J) x := by
    intro l
    induction l with
    | nil => exact hcyc_init
    | cons i l ih =>
      intro v
      have he := ih (G.model.ad v (r.rootE (outLift d J i)))
      rw [bracket] at he
      exact (Submodule.add_mem_iff_left _ (cyclic_step (ih v) i)).mp he
  have hcyc_lie : ∀ {y : A}, y ∈ cyclic (E_out r J) x → ∀ v : G.lie,
      field G v y ∈ cyclic (E_out r J) x := by
    intro y hy v
    induction hy using Submodule.span_induction with
    | mem _ hm => obtain ⟨l, rfl⟩ := hm; exact hcyc_word l v
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
  have hcyc_lower : ∀ {u : G.Point K}, u ∈ F.Uminus → ∀ l : List ↥(outRoots d J),
      G.regularR u (word (E_out r J) l x) ∈ cyclic (E_out r J) x := by
    intro u hu l
    induction l with
    | nil =>
      change G.regularR u x ∈ _
      rw [((induced_iff sep).mp hx).2 u hu]
      exact cyclic_self _ _
    | cons i l ih =>
      change G.regularR u (field G (r.rootE (outLift d J i)) (word (E_out r J) l x)) ∈ _
      rw [CharTwo.AffineGroup.Cartier.conjugate]
      exact hcyc_lie ih _
  -- Weight of traceOpOut r J x is -(lam + lam)
  have htrace_eig : Eigen F (-(lam + lam)) (traceOpOut r J x) := by
    rw [traceOpOut_eq_P]
    have h1 := r.P_weight ((induced_iff sep).mp hx).1 (outList d J)
    have hsum : ((outList d J).map Subtype.val).sum = deltaFace d J := by
      rw [outList, List.map_map]
      have h2 : ((Finset.univ : Finset ↥(outRoots d J)).toList.map
          (fun i : outRoots d J => i.val)).sum = ∑ i : outRoots d J, i.val := by
        rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
      change ((Finset.univ : Finset ↥(outRoots d J)).toList.map
        (fun i : outRoots d J => i.val)).sum = _
      rw [h2, Finset.sum_coe_sort (outRoots d J) (fun a => a), outRoots, ← deltaFace_eq_sum_sdiff]
    rw [hsum, neg_add_rev, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  have htrace_torus : ∀ {v : G.lie}, v ∈ subgroupLie F.T.τ.range →
      field G v (traceOpOut r J x) = 0 := fun ht => by
    rw [htrace_eig.tangent sep ht, F.T.dChar_neg ht, F.T.dChar_add ht,
      CharTwo.add_self_eq_zero, neg_zero, zero_smul]
  have hkills_out : ∀ i : outRoots d J, E_out r J i (traceOpOut r J x) = 0 := fun i => by
    have he := hrel.overweight (i :: Finset.univ.toList) (by
      rw [wt_cons, wt_list]; exact lt_add_of_pos_left _ (hrel.pos i))
    exact LinearMap.congr_fun he x
  have hkills_pos : ∀ {c : F.P} {w : G.lie}, F.T.Weight c w → 0 < d.height c →
      field G w (traceOpOut r J x) = 0 := by
    intro c w hw hcpos
    by_cases hw0 : w = 0
    · rw [hw0, map_zero, LinearMap.zero_apply]
    obtain ⟨k, a, _, rfl⟩ := h.positive_vector hw hw0 hcpos
    rw [map_smul, LinearMap.smul_apply]
    by_cases hk : k.val ∈ subsystem d J
    · change a • E_in r J ⟨k.val, hk⟩ (traceOpOut r J x) = 0
      rw [traceOut_kills_in J r h hJ.1 hEin_kill ⟨k.val, hk⟩, smul_zero]
    · change a • E_out r J ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩ (traceOpOut r J x) = 0
      rw [hkills_out _, smul_zero]
  have hon_weight : ∀ {b : F.P} {v : G.lie}, F.T.Weight b v →
      field G v (traceOpOut r J x) = 0 := by
    intro b v hv
    by_cases hz : traceOpOut r J x = 0
    · rw [hz, map_zero]
    suffices aux : ∀ n : ℕ, ∀ c : F.P, -(n : ℤ) < d.height c → ∀ w : G.lie, F.T.Weight c w →
        field G w (traceOpOut r J x) = 0 from aux ((-d.height b).toNat + 1) b (by omega) v hv
    intro n
    induction n with
    | zero => intro c hgt w hw; exact hkills_pos hw (by omega)
    | succ n ih =>
      intro c hgt w hw
      by_cases hc0 : c = 0
      · subst c; exact htrace_torus (hc _ hw)
      have hm : field G w (traceOpOut r J x) ∈ cyclic (E_out r J) x :=
        hcyc_word Finset.univ.toList w
      have hk : ∀ i : outRoots d J, E_out r J i (field G w (traceOpOut r J x)) = 0 := by
        intro i
        have ht := ih (i.val + c) (by
          rw [d.height_add]; have : 0 < d.height i.val := h.support.positive _ (outLift d J i).property; omega)
          _ ((r.E_weight (outLift d J i)).ad hw)
        rw [bracket, show field G (r.rootE (outLift d J i)) (traceOpOut r J x) = 0 from hkills_out i,
          map_zero, add_zero] at ht
        exact ht
      obtain ⟨k, hk'⟩ := hrel.socle hz hm hk
      exact (htrace_eig.field_shift hw).distinct (hk' ▸ htrace_eig.scale k)
        (fun heq => hc0 (add_left_cancel (heq.trans (add_zero _).symm)))
  have hkills_all : ∀ v : G.lie, field G v (traceOpOut r J x) = 0 := fun v =>
    h.kills hc (fun _ ht => htrace_torus ht)
      (fun b hb => hkills_pos (r.root b hb).plus.vector_weight (h.support.positive b hb))
      (fun b hb => hon_weight (r.root b hb).minus.vector_weight) v
  have htrace_lower : Lower F (traceOpOut r J x) := by
    by_cases hz : traceOpOut r J x = 0
    · intro u _; rw [hz, map_zero]
    apply lower_of_generators r
    intro b hb t
    let q := (r.root b hb).minus
    let z := q.u t
    have hm : G.regularR z (traceOpOut r J x) ∈ cyclic (E_out r J) x :=
      hcyc_lower ((r.root b hb).negative t) Finset.univ.toList
    have hk : ∀ i : outRoots d J, E_out r J i (G.regularR z (traceOpOut r J x)) = 0 := by
      intro i
      have he := congrArg (G.regularR z) (hkills_all (localAd z⁻¹ (r.rootE (outLift d J i))))
      rw [CharTwo.AffineGroup.Cartier.conjugate, ← localAd_mul, mul_inv_cancel, localAd_one,
        map_zero] at he
      exact he
    obtain ⟨c, hc'⟩ := hrel.socle hz hm hk
    change c • traceOpOut r J x = G.regularR z (traceOpOut r J x) at hc'
    have he : c ^ 2 • traceOpOut r J x = (1 : K) • traceOpOut r J x := by
      rw [pow_two, mul_smul, hc', ← map_smul, hc', ← mul_apply_eq_comp, ← map_mul,
        show z * z = 1 by unfold z; rw [← q.add, CharTwo.add_self_eq_zero, q.zero],
        map_one, one_apply_eq_self, one_smul]
    have hc1 : c = 1 := frobenius_inj K 2 (by
      rw [frobenius_def, frobenius_def, one_pow]
      exact smul_left_injective K hz he)
    rw [hc1, one_smul] at hc'
    exact hc'.symm
  have hh := smooth_square sep s hkills_all
  obtain ⟨y, hy⟩ := squares_root (fun z => IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)) hh
  refine ⟨y, inducedSpace_root ?_, hy⟩
  rw [hy, induced_iff sep]
  exact ⟨htrace_eig, htrace_lower⟩

/-- Applying `traceOpIn r J` to any `x ∈ d.inducedSpace d.rootSum` lands in
`d.inducedSpace (deltaFace d J)` (when `traceOpIn r J x ≠ 0`, or even identically!). -/
theorem traceIn_mem_deltaFace (r : d.RootGroups) (h : r.RootSpaces) (hc : F.T.SelfCentralizing)
    (sep : G.separating) (hr : d.NoDouble) (o : d.Opposes) (hJ : OppositionStable d J)
    {x : A} (hx : x ∈ d.inducedSpace d.rootSum) :
    traceOpIn r J x ∈ d.inducedSpace (deltaFace d J) := by
  classical
  by_cases ha0 : traceOpIn r J x = 0
  · rw [ha0]; exact Submodule.zero_mem _
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  have hδ := (deltaFace_mem_face h.support hr o hJ).1
  have hrelIn := relationsIn J r h
  obtain ⟨heig_x, hlow_x⟩ := (induced_iff sep).mp hx
  -- 1. Eigenweight of traceOpIn r J x is -deltaFace d J
  have ha_eig : Eigen F (-deltaFace d J) (traceOpIn r J x) := by
    rw [traceOpIn_eq_P]
    have h1 := r.P_weight heig_x (inList d J)
    have hsum : ((inList d J).map Subtype.val).sum = ∑ b ∈ subsystem d J, b := by
      rw [inList, List.map_map]
      have h2 : ((Finset.univ : Finset ↥(subsystem d J)).toList.map
          (fun i : subsystem d J => i.val)).sum = ∑ i : subsystem d J, i.val := by
        rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
      change ((Finset.univ : Finset ↥(subsystem d J)).toList.map
        (fun i : subsystem d J => i.val)).sum = _
      rw [h2, Finset.sum_coe_sort (subsystem d J) (fun a => a)]
    rw [hsum, show -d.rootSum + ∑ b ∈ subsystem d J, b = -deltaFace d J by
      rw [deltaFace, rootSum]; abel] at h1
    exact h1
  -- 2. Lower F (traceOpIn r J x): split γ ∈ outRoots vs γ ∈ subsystem d J
  rw [induced_iff sep]
  refine ⟨ha_eig, lower_of_generators r fun γ hγ t => ?_⟩
  by_cases hγS : γ ∈ subsystem d J
  · -- Case γ ∈ subsystem d J: Levi cyclic module + relationsIn.socle!
    let leviLie : Submodule K G.lie :=
      Submodule.span K ({v : G.lie | v ∈ subgroupLie F.T.τ.range} ∪
        {v : G.lie | ∃ i : subsystem d J, v = (r.root i.val (inLift d J i).property).plus.vector} ∪
        {v : G.lie | ∃ i : subsystem d J, v = (r.root i.val (inLift d J i).property).minus.vector})
    have hlevi_of_weight : ∀ {c : F.P} {w : G.lie}, c ∈ spanRoots J → F.T.Weight c w → w ∈ leviLie := by
      intro c w hcspan hw
      by_cases hw0 : w = 0
      · rw [hw0]; exact Submodule.zero_mem _
      by_cases hc0 : c = 0
      · subst c
        exact Submodule.subset_span (Or.inl (Or.inl (hc w hw)))
      rcases h.support c hc0 w hw0 hw with hpos | hneg
      · have hmem := mem_subsystem_of_mem_span h.support hJ.1 hpos hcspan
        obtain ⟨a, rfl⟩ := h.plus c hpos w hw
        exact Submodule.smul_mem _ a (Submodule.subset_span (Or.inl (Or.inr ⟨⟨c, hmem⟩, rfl⟩)))
      · have hmem := mem_subsystem_of_mem_span h.support hJ.1 hneg (Submodule.neg_mem _ hcspan)
        obtain ⟨a, rfl⟩ := h.minus (-c) hneg w (by rwa [neg_neg])
        exact Submodule.smul_mem _ a (Submodule.subset_span (Or.inr ⟨⟨-c, hmem⟩, rfl⟩))
    have hsub_span : ∀ i : subsystem d J, i.val ∈ spanRoots J := fun i => by
      obtain ⟨c, hc'⟩ := exists_nat_combo_of_mem_closure (mem_subsystem.mp i.property).2
      rw [← hc']
      exact Submodule.sum_mem _ fun α hα =>
        Submodule.smul_mem _ (c α : ℤ) (Submodule.subset_span hα)
    have hlevi_ad : ∀ {v : G.lie}, v ∈ leviLie → ∀ i : subsystem d J,
        G.model.ad v (r.rootE (inLift d J i)) ∈ leviLie := by
      intro v hv i
      induction hv using Submodule.span_induction with
      | mem w hw =>
        rcases hw with (ht | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · have hw0 : F.T.Weight 0 w := F.T.tangent_weight_zero ht
          exact hlevi_of_weight (by rw [zero_add]; exact hsub_span i) (hw0.ad (r.E_weight (inLift d J i)))
        · exact hlevi_of_weight (Submodule.add_mem _ (hsub_span j) (hsub_span i))
            ((r.E_weight (inLift d J j)).ad (r.E_weight (inLift d J i)))
        · exact hlevi_of_weight (Submodule.add_mem _ (Submodule.neg_mem _ (hsub_span j)) (hsub_span i))
            ((r.root j.val (inLift d J j).property).minus.vector_weight.ad (r.E_weight (inLift d J i)))
      | zero => rw [ad_symm, map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 =>
        rw [ad_symm, map_add]
        exact Submodule.add_mem _ (by rw [ad_symm]; exact ih1) (by rw [ad_symm]; exact ih2)
      | smul _ _ _ ih => rw [ad_symm, map_smul, ad_symm]; exact Submodule.smul_mem _ _ ih
    have hcyc_init : ∀ {v : G.lie}, v ∈ leviLie → field G v x ∈ cyclic (E_in r J) x := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem w hw =>
        rcases hw with (ht | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · rw [heig_x.tangent sep ht]; exact Submodule.smul_mem _ _ (cyclic_self _ _)
        · exact cyclic_step (cyclic_self (E_in r J) x) j
        · rw [hlow_x.kills sep]; exact Submodule.zero_mem _
      | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ih1 ih2
      | smul _ _ _ ih => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ ih
    have hcyc_word : ∀ (l : List ↥(subsystem d J)) {v : G.lie}, v ∈ leviLie →
        field G v (word (E_in r J) l x) ∈ cyclic (E_in r J) x := by
      intro l
      induction l with
      | nil => intro v hv; exact hcyc_init hv
      | cons i l ih =>
        intro v hv
        have he := ih (hlevi_ad hv i)
        rw [bracket] at he
        exact (Submodule.add_mem_iff_left _ (cyclic_step (ih hv) i)).mp he
    have hcyc_lie : ∀ {y : A}, y ∈ cyclic (E_in r J) x → ∀ {v : G.lie}, v ∈ leviLie →
        field G v y ∈ cyclic (E_in r J) x := by
      intro y hy v hv
      induction hy using Submodule.span_induction with
      | mem _ hm => obtain ⟨l, rfl⟩ := hm; exact hcyc_word l hv
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
      | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
    have hlevi_localAd : ∀ (j : subsystem d J) (s : K) (i : subsystem d J),
        localAd ((r.root j.val (inLift d J j).property).minus.u s) (r.rootE (inLift d J i)) ∈ leviLie := by
      intro j s i
      let q := (r.root j.val (inLift d J j).property).minus
      obtain ⟨N, _, he⟩ := q.expansion (r.rootE (inLift d J i))
      rw [he]
      refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
      exact hlevi_of_weight
        (Submodule.add_mem _ (hsub_span i) (Submodule.smul_mem _ (m : ℤ) (Submodule.neg_mem _ (hsub_span j))))
        (q.term_weight (r.E_weight (inLift d J i)) m)
    have hcyc_lower : ∀ (j : subsystem d J) (s : K) (l : List ↥(subsystem d J)),
        G.regularR ((r.root j.val (inLift d J j).property).minus.u s) (word (E_in r J) l x) ∈
          cyclic (E_in r J) x := by
      intro j s l
      induction l with
      | nil =>
        change G.regularR _ x ∈ _
        rw [hlow_x _ ((r.root j.val (inLift d J j).property).negative s)]
        exact cyclic_self _ _
      | cons i l ih =>
        change G.regularR _ (field G (r.rootE (inLift d J i)) (word (E_in r J) l x)) ∈ _
        rw [CharTwo.AffineGroup.Cartier.conjugate]
        exact hcyc_lie ih (hlevi_localAd j s i)
    -- Kill positive roots in subsystem d J and coroots of subsystem d J
    have hkills_in_pos : ∀ i : subsystem d J, E_in r J i (traceOpIn r J x) = 0 := fun i =>
      LinearMap.congr_fun (hrelIn.overweight (i :: Finset.univ.toList)
        (by rw [wt_cons, wt_list]; exact lt_add_of_pos_left _ (hrelIn.pos i))) x
    have hkills_coroot : ∀ i : subsystem d J,
        field G (r.root i.val (inLift d J i).property).corootTangent (traceOpIn r J x) = 0 := by
      intro i
      rw [ha_eig.tangent sep (r.root i.val (inLift d J i).property).coroot_mem,
        (r.root i.val (inLift d J i).property).coroot_pair, neg_pair,
        pair_eq_zero_of_mem_subsystem hJroot hδ.2 i.property, neg_zero, Int.cast_zero, zero_smul]
    -- Kill negative root vectors in subsystem d J by descending height induction
    have hkills_in_neg : ∀ n : ℕ, ∀ c : F.P, c ∈ spanRoots J → -(n : ℤ) < d.height c →
        c ≠ 0 → ∀ w : G.lie, F.T.Weight c w → field G w (traceOpIn r J x) = 0 := by
      intro n
      induction n with
      | zero =>
        intro c hcspan hgt hc0 w hw
        by_cases hw0 : w = 0
        · rw [hw0, map_zero, LinearMap.zero_apply]
        obtain ⟨k, a, hk, rfl⟩ := h.positive_vector hw hw0 (by omega)
        have hkS : k.val ∈ subsystem d J := mem_subsystem_of_mem_span h.support hJ.1 k.property (hk ▸ hcspan)
        rw [map_smul, LinearMap.smul_apply]
        change a • E_in r J ⟨k.val, hkS⟩ (traceOpIn r J x) = 0
        rw [hkills_in_pos ⟨k.val, hkS⟩, smul_zero]
      | succ n ih =>
        intro c hcspan hgt hc0 w hw
        by_cases hcpos : 0 < d.height c
        · by_cases hw0 : w = 0
          · rw [hw0, map_zero, LinearMap.zero_apply]
          obtain ⟨k, a, hk, rfl⟩ := h.positive_vector hw hw0 hcpos
          have hkS : k.val ∈ subsystem d J := mem_subsystem_of_mem_span h.support hJ.1 k.property (hk ▸ hcspan)
          rw [map_smul, LinearMap.smul_apply]
          change a • E_in r J ⟨k.val, hkS⟩ (traceOpIn r J x) = 0
          rw [hkills_in_pos ⟨k.val, hkS⟩, smul_zero]
        have hm : field G w (traceOpIn r J x) ∈ cyclic (E_in r J) x :=
          hcyc_word Finset.univ.toList (hlevi_of_weight hcspan hw)
        have hk : ∀ i : subsystem d J, E_in r J i (field G w (traceOpIn r J x)) = 0 := by
          intro i
          have hbr := bracket (r.rootE (inLift d J i)) w (traceOpIn r J x)
          rw [show field G (r.rootE (inLift d J i)) (traceOpIn r J x) = 0 from hkills_in_pos i,
            map_zero, add_zero] at hbr
          change field G (r.rootE (inLift d J i)) (field G w (traceOpIn r J x)) = 0
          rw [← hbr]
          by_cases hic : i.val + c = 0
          · have hci : c = -i.val := eq_neg_of_add_eq_zero_right hic
            obtain ⟨a, rfl⟩ := h.minus i.val (inLift d J i).property w (hci ▸ hw)
            rw [map_smul, ad_symm]
            change field G (a • G.model.ad (r.root i.val (inLift d J i).property).minus.vector
              (r.root i.val (inLift d J i).property).plus.vector) (traceOpIn r J x) = 0
            rw [(r.root i.val (inLift d J i).property).coroot_bracket (inLift d J i).property,
              map_smul, LinearMap.smul_apply, hkills_coroot i, smul_zero]
          · exact ih (i.val + c) (Submodule.add_mem _ (hsub_span i) hcspan)
              (by rw [d.height_add]; have : 0 < d.height i.val := h.support.positive _ (inLift d J i).property; omega)
              hic _ ((r.E_weight (inLift d J i)).ad hw)
        obtain ⟨k, hk'⟩ := hrelIn.socle ha0 hm hk
        exact (ha_eig.field_shift hw).distinct (hk' ▸ ha_eig.scale k)
          (fun heq => hc0 (add_left_cancel (heq.trans (add_zero _).symm)))
    -- Conclude G.regularR z a = a using relationsIn.socle + involution z * z = 1
    let j : subsystem d J := ⟨γ, hγS⟩
    let q := (r.root j.val (inLift d J j).property).minus
    let z := q.u t
    have hm : G.regularR z (traceOpIn r J x) ∈ cyclic (E_in r J) x :=
      hcyc_lower j t Finset.univ.toList
    have hk : ∀ i : subsystem d J, E_in r J i (G.regularR z (traceOpIn r J x)) = 0 := by
      intro i
      change field G (r.rootE (inLift d J i)) (G.regularR z (traceOpIn r J x)) = 0
      have hconj := CharTwo.AffineGroup.Cartier.conjugate (G := G) z
        (localAd z (r.rootE (inLift d J i))) (traceOpIn r J x)
      rw [← localAd_mul,
        show z * z = 1 by unfold z; rw [← q.add, CharTwo.add_self_eq_zero, q.zero],
        localAd_one] at hconj
      rw [← hconj]
      obtain ⟨N, _, he⟩ := q.expansion (r.rootE (inLift d J i))
      rw [show localAd z (r.rootE (inLift d J i)) = _ from he t, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [map_smul, LinearMap.smul_apply, map_smul]
      suffices hkill : field G (q.term (r.rootE (inLift d J i)) m) (traceOpIn r J x) = 0 by
        rw [hkill, map_zero, smul_zero]
      have htw := q.term_weight (r.E_weight (inLift d J i)) m
      have htspan : i.val + (m : ℤ) • -j.val ∈ spanRoots J :=
        Submodule.add_mem _ (hsub_span i) (Submodule.smul_mem _ (m : ℤ) (Submodule.neg_mem _ (hsub_span j)))
      by_cases h0 : i.val + (m : ℤ) • -j.val = 0
      · rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rw [Nat.cast_zero, zero_smul, add_zero] at h0
          exact (((d.positive i.val).mp (inLift d J i).property).1 h0).elim
        · have heq : i.val = (m : ℤ) • j.val := by
            rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero] at h0; exact h0
          have hm1 : m = 1 := by
            by_contra hne
            exact hr.multiple (inLift d J j).property m (by omega)
              (by change (m : ℤ) • j.val ∈ d.roots; rw [← heq]; exact (inLift d J i).property)
          subst m
          rw [Nat.cast_one, one_smul] at heq
          have hij : i = j := Subtype.ext heq
          subst hij
          rw [Parameter.term_one, ad_symm]
          change field G (G.model.ad (r.root j.val (inLift d J j).property).minus.vector
            (r.root j.val (inLift d J j).property).plus.vector) (traceOpIn r J x) = 0
          rw [(r.root j.val (inLift d J j).property).coroot_bracket (inLift d J j).property]
          exact hkills_coroot j
      · exact hkills_in_neg ((-d.height (i.val + (m : ℤ) • -j.val)).toNat + 1) _ htspan
          (by omega) h0 _ htw
    obtain ⟨c, hc'⟩ := hrelIn.socle ha0 hm hk
    change c • traceOpIn r J x = G.regularR z (traceOpIn r J x) at hc'
    have he : c ^ 2 • traceOpIn r J x = (1 : K) • traceOpIn r J x := by
      rw [pow_two, mul_smul, hc', ← map_smul, hc', ← mul_apply_eq_comp, ← map_mul,
        show z * z = 1 by unfold z; rw [← q.add, CharTwo.add_self_eq_zero, q.zero],
        map_one, one_apply_eq_self, one_smul]
    have hc1 : c = 1 := frobenius_inj K 2 (by
      rw [frobenius_def, frobenius_def, one_pow]
      exact smul_left_injective K ha0 he)
    rw [hc1, one_smul] at hc'
    exact hc'.symm
  · -- Case γ ∈ outRoots d J: negative out-root vectors commute past E_in and stay negative out-roots!
    have hγout : γ ∈ outRoots d J := Finset.mem_sdiff.mpr ⟨hγ, hγS⟩
    have hkill_neg_out : ∀ (l : List ↥(subsystem d J)) (δ : outRoots d J),
        field G (r.root δ.val (outLift d J δ).property).minus.vector (word (E_in r J) l x) = 0 := by
      intro l
      induction l with
      | nil =>
        intro δ
        exact hlow_x.kills sep (r.root δ.val (outLift d J δ).property)
      | cons i l ih =>
        intro δ
        change field G (r.root δ.val (outLift d J δ).property).minus.vector
          (field G (r.rootE (inLift d J i)) (word (E_in r J) l x)) = 0
        have hbr := bracket (r.root δ.val (outLift d J δ).property).minus.vector
          (r.rootE (inLift d J i)) (word (E_in r J) l x)
        rw [show field G (r.root δ.val (outLift d J δ).property).minus.vector (word (E_in r J) l x) = 0
          from ih δ, map_zero, add_zero] at hbr
        rw [← hbr]
        by_cases had : G.model.ad (r.root δ.val (outLift d J δ).property).minus.vector
            (r.rootE (inLift d J i)) = 0
        · rw [had, map_zero, LinearMap.zero_apply]
        have hw := (r.root δ.val (outLift d J δ).property).minus.vector_weight.ad
          (r.E_weight (inLift d J i))
        have hnot := subsystem_sub_outside_not_pos h.support hJ.1 i.property δ.property (by decide : 0 < 1)
        rw [Nat.cast_one, one_smul, sub_eq_add_neg, add_comm] at hnot
        have hneg : -(-δ.val + i.val) ∈ d.roots :=
          (h.support _ hnot.1 _ had hw).resolve_left hnot.2
        have hneg_out : -(-δ.val + i.val) ∈ outRoots d J := by
          refine Finset.mem_sdiff.mpr ⟨hneg, fun hsub => ?_⟩
          have hδsub : δ.val ∈ subsystem d J := by
            refine mem_subsystem.mpr ⟨(outLift d J δ).property, ?_⟩
            have heq : δ.val = -(-δ.val + i.val) + i.val := by abel
            rw [heq]
            exact AddSubmonoid.add_mem _ (mem_subsystem.mp hsub).2 (mem_subsystem.mp i.property).2
          exact (Finset.mem_sdiff.mp δ.property).2 hδsub
        obtain ⟨c, hc'⟩ := h.minus _ hneg _ (by rwa [neg_neg])
        rw [hc', map_smul, LinearMap.smul_apply]
        have h0 := ih ⟨-(-δ.val + i.val), hneg_out⟩
        exact (congrArg (c • ·) h0).trans (smul_zero _)
    have hfix_out : ∀ (l : List ↥(subsystem d J)),
        G.regularR ((r.root γ hγ).minus.u t) (word (E_in r J) l x) = word (E_in r J) l x := by
      intro l
      induction l with
      | nil => exact hlow_x _ ((r.root γ hγ).negative t)
      | cons i l ih =>
        let q := (r.root γ hγ).minus
        change G.regularR (q.u t) (field G (r.rootE (inLift d J i)) (word (E_in r J) l x)) =
          E_in r J i (word (E_in r J) l x)
        rw [CharTwo.AffineGroup.Cartier.conjugate, ih]
        obtain ⟨N, hN, he⟩ := q.expansion (r.rootE (inLift d J i))
        rw [he, map_sum, LinearMap.sum_apply,
          Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega : 0 < N))]
        · rw [pow_zero, one_smul, q.term_zero]; rfl
        · intro m _ hm
          rw [map_smul, LinearMap.smul_apply]
          by_cases htm : q.term (r.rootE (inLift d J i)) m = 0
          · rw [htm, map_zero, LinearMap.zero_apply, smul_zero]
          have htw := q.term_weight (r.E_weight (inLift d J i)) m
          have hnot := subsystem_sub_outside_not_pos h.support hJ.1 i.property hγout
            (Nat.pos_of_ne_zero hm)
          have hwt_eq : i.val + (m : ℤ) • -γ = i.val - (m : ℤ) • γ := by
            rw [smul_neg, sub_eq_add_neg]
          rw [← hwt_eq] at hnot
          have hneg : -(i.val + (m : ℤ) • -γ) ∈ d.roots :=
            (h.support _ hnot.1 _ htm htw).resolve_left hnot.2
          have hneg_out : -(i.val + (m : ℤ) • -γ) ∈ outRoots d J := by
            refine Finset.mem_sdiff.mpr ⟨hneg, fun hsub => ?_⟩
            have hmγ : (m : ℤ) • γ ∈ AddSubmonoid.closure (J : Set F.P) := by
              have heq : (m : ℤ) • γ = -(i.val + (m : ℤ) • -γ) + i.val := by
                rw [smul_neg]; abel
              rw [heq]
              exact AddSubmonoid.add_mem _ (mem_subsystem.mp hsub).2 (mem_subsystem.mp i.property).2
            obtain ⟨cm, hcm⟩ := exists_nat_combo_of_mem_closure hmγ
            have hγcl : γ ∈ AddSubmonoid.closure (simpleRoots d.roots : Set F.P) := by
              rw [← h.support.positive.simple_closure (Finset.Subset.refl _)]
              exact AddSubmonoid.subset_closure hγ
            obtain ⟨cγ, hcγ⟩ := exists_nat_combo_of_mem_closure hγcl
            obtain ⟨α, hα, hαpos⟩ := exists_pos_coeff_outside hJ.1 hcγ hγout
            have hsum : ∑ θ ∈ simpleRoots d.roots, ((m * cγ θ : ℕ) : ℤ) • θ =
                ∑ θ ∈ simpleRoots d.roots, (if θ ∈ J then (cm θ : ℤ) else 0) • θ := by
              have h1 : ∑ θ ∈ simpleRoots d.roots, ((m * cγ θ : ℕ) : ℤ) • θ = (m : ℤ) • γ := by
                rw [← hcγ, Finset.smul_sum]
                exact Finset.sum_congr rfl fun θ _ => by
                  simp only [Nat.cast_mul, mul_smul, natCast_zsmul]
              rw [h1, ← hcm, ← Finset.sum_subset hJ.1 (fun θ _ hθ => by simp [hθ])]
              exact (Finset.sum_congr rfl fun θ hθ => by simp [hθ]).symm
            have huniq := simpleRoots_coords_unique h.support hsum α (Finset.mem_sdiff.mp hα).1
            rw [ite_eq_right (Finset.mem_sdiff.mp hα).2] at huniq
            have : 0 < m * cγ α := Nat.mul_pos (Nat.pos_of_ne_zero hm) hαpos
            omega
          obtain ⟨c, hc'⟩ := h.minus _ hneg _ (by rwa [neg_neg])
          rw [hc', map_smul, LinearMap.smul_apply]
          have h0 := hkill_neg_out l ⟨-(i.val + (m : ℤ) • -γ), hneg_out⟩
          exact (congrArg (fun z => (t ^ m) • (c • z)) h0).trans (by rw [smul_zero, smul_zero])
    exact hfix_out Finset.univ.toList

/-- Existence of a Frobenius splitting section `a_J ∈ d.inducedSpace (deltaFace d J)` with
`traceOpOut r J a_J = 1` and `cartier K ↥(outRoots d J) (partialChart r J a_J) = 1`. -/
theorem exists_face_trace_one (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth)
    (hJ : OppositionStable d J) :
    ∃ a ∈ d.inducedSpace (deltaFace d J),
      traceOpOut p.parameters J a = 1 ∧
      cartier K ↥(outRoots d J) (partialChart p.parameters J a) = 1 := by
  obtain ⟨x, _, hx, _, _, htr, _⟩ := p.sectionData.trace_one h hr hc s
  let a := traceOpIn p.parameters J x
  have ha_mem : a ∈ d.inducedSpace (deltaFace d J) :=
    traceIn_mem_deltaFace J p.parameters h hc p.separates hr p.opposes hJ hx
  have ha_tr : traceOpOut p.parameters J a = 1 := by
    change (traceOpOut p.parameters J * traceOpIn p.parameters J) x = 1
    rw [traceOpOut_comp_traceOpIn p.parameters h J]
    exact htr
  have ha_cart : cartier K ↥(outRoots d J) (partialChart p.parameters J a) = 1 := by
    apply frobenius_inj _ 2
    rw [frobenius_def, frobenius_def, one_pow,
      ← traceOut_on_chart J p.parameters h p.separates hJ.1 a, ha_tr, map_one]
  exact ⟨a, ha_mem, ha_tr, ha_cart⟩

/-- Embedding of `cartanFace d J` into `A` as a subalgebra of regular functions on `G`. -/
def faceAsFunction (d : F.Data) (J : Finset F.P) (sep : G.separating) : cartanFace d J →ₐ[K] A :=
  (d.asFunction sep).comp (faceIncl d J)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceAsFunction_injective (d : F.Data) (J : Finset F.P) (sep : G.separating) :
    Function.Injective (faceAsFunction d J sep) :=
  (d.asFunction_injective sep).comp (faceIncl_injective d J)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceAsFunction_incl (d : F.Data) (J : Finset F.P) (sep : G.separating) (i : face d J)
    (u : (cartanFaceFamily d J).space i) :
    G.regular (faceAsFunction d J sep ((cartanFaceFamily d J).incl i u)) = u.val := by
  rw [faceAsFunction, AlgHom.comp_apply, faceIncl_incl]
  exact d.asFunction_incl sep (faceToΛ d J i) u

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem topSection_mem_face (p : d.OrdinaryData) (i : face d J) :
    p.topSection (faceToΛ d J i) ∈ d.inducedSpace i.val :=
  p.topSection_mem (faceToΛ d J i)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceAsFunction_mem (d : F.Data) (J : Finset F.P) (sep : G.separating) (i : face d J)
    (u : (cartanFaceFamily d J).space i) :
    faceAsFunction d J sep ((cartanFaceFamily d J).incl i u) ∈ d.inducedSpace i.val := by
  rw [d.mem_inducedSpace, faceAsFunction_incl]
  exact u.property

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceAsFunction_of_mem (d : F.Data) (J : Finset F.P) (sep : G.separating) {i : face d J}
    {a : A} (ha : a ∈ d.inducedSpace i.val) :
    faceAsFunction d J sep ((cartanFaceFamily d J).incl i ⟨G.regular a, ha⟩) = a :=
  regular_injective sep (faceAsFunction_incl d J sep _ _)

/-- The partial polynomial cell on `cartanFaceFamily d J` with variables `outRoots d J`. -/
def partialCell [IsDomain A] (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hJ : OppositionStable d J) :
    Cell (cartanFaceFamily d J) ↥(outRoots d J) where
  res i := (partialChart p.parameters J).toLinearMap.comp
    ((faceAsFunction d J p.separates).toLinearMap.comp ((cartanFaceFamily d J).incl i))
  injective i := by
    intro u v heq
    have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
    have h1 := partialChart_injective J p.parameters h hc p.separates hJroot
      (faceAsFunction_mem d J p.separates i u) (faceAsFunction_mem d J p.separates i v)
      i.property.2 heq
    exact Subtype.ext ((faceAsFunction_incl d J p.separates i u).symm.trans
      ((congrArg G.regular h1).trans (faceAsFunction_incl d J p.separates i v)))
  one := by
    change partialChart p.parameters J (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl _ _)) = 1
    rw [IndexedAlgebra.incl_unit, map_one, map_one]
  product i j u v := by
    change partialChart p.parameters J (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl _ _)) = _
    rw [← (cartanFaceFamily d J).incl_mul, map_mul, map_mul]
    rfl

theorem partialCell_res [IsDomain A] (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hJ : OppositionStable d J) {i : face d J} {x : A}
    (hx : x ∈ d.inducedSpace i.val) :
    (partialCell J p h hc hJ).res i ⟨G.regular x, hx⟩ = partialChart p.parameters J x := by
  change partialChart p.parameters J (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl i _)) = _
  rw [faceAsFunction_of_mem d J p.separates hx]

theorem partialCell_pure [IsDomain A] (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hc : F.T.SelfCentralizing) (hJ : OppositionStable d J) {i : face d J} {x : A}
    (hx : x ∈ d.inducedSpace i.val) :
    ∃ z : cartanFace d J, (partialCell J p h hc hJ).Pure i z (partialChart p.parameters J x) :=
  ⟨_, _, rfl, partialCell_res J p h hc hJ hx⟩

theorem partialCell_stable [IsDomain A] (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth)
    (hJ : OppositionStable d J) :
    (partialCell J p h hc hJ).Stable ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩ := by
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩
  refine ⟨face_chamber h.support hr p.opposes hJ, fun i u => ?_, fun i j k hijk hj u => ?_⟩
  · have hx := faceAsFunction_mem d J p.separates (key δ i) u
    obtain ⟨y, hy, hy2⟩ := traceOut_root J p.parameters h hc p.separates s hr p.opposes hJ
      (face_subset_faceLattice d J i.property) hx
    refine ⟨⟨G.regular y, hy⟩, ?_⟩
    rw [partialCell_res J p h hc hJ hy]
    apply frobenius_inj _ 2
    rw [frobenius_def, frobenius_def, ← map_pow, hy2,
      traceOut_on_chart J p.parameters h p.separates hJ.1]
    rfl
  · let l := k.val - i.val
    have hl : l ∈ faceLattice d J :=
      (faceLattice d J).sub_mem (face_subset_faceLattice d J k.property)
        (face_subset_faceLattice d J i.property)
    have he : j.val = δ.val + (l + l) := by
      have h' : (i.val + i.val) + j.val = δ.val + (k.val + k.val) := congrArg Subtype.val hijk
      unfold l
      rw [← add_sub_add_comm, ← add_sub_assoc, ← h']
      abel
    have hx := faceAsFunction_mem d J p.separates j u
    rw [he] at hx
    obtain ⟨y, hy, hy2⟩ := traceOut_root J p.parameters h hc p.separates s hr p.opposes hJ hl hx
    have hz : y = 0 := by
      by_contra hn
      have hn' : G.Induced d.weights l ≠ ⊥ := by
        intro hb
        have hm := d.mem_inducedSpace.mp hy
        rw [hb, Submodule.mem_bot] at hm
        exact hn (p.big.regular_injective (hm.trans (map_zero _).symm))
      have hd := induced_dominant p.big p.parameters (p.parameters.contracts p.positive) hn'
      exact hj ⟨⟨l, (mem_face_iff_faceLattice_dominant.mpr ⟨hl, hd⟩)⟩, Subtype.ext he⟩
    have hy0 : traceOpOut p.parameters J (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl j u)) = 0 := by
      rw [← hy2, hz, zero_pow (by decide : 2 ≠ 0)]
    apply frobenius_inj _ 2
    rw [frobenius_def, frobenius_def, zero_pow (by decide : 2 ≠ 0)]
    change cartier K ↥(outRoots d J) (partialChart p.parameters J _) ^ 2 = 0
    rw [← traceOut_on_chart J p.parameters h p.separates hJ.1]
    change partialChart p.parameters J
      (traceOpOut p.parameters J (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl j u))) = 0
    rw [hy0, map_zero]

/-- Fullness of the partial cell `partialCell` on `outRoots d J`. -/
theorem partialCell_full [IsDomain A] (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth)
    (hJ : OppositionStable d J) :
    (partialCell J p h hc hJ).Full := by
  have hrel := relationsOut J p.parameters h hJ.1
  have htop_chart : ∀ k : face d J,
      partialChart p.parameters J (p.topSection (faceToΛ d J k)) = 1 := fun k => by
    apply Polar.polynomial_ext
    intro z
    rw [partialChart_at, map_one]
    exact p.topSection_at_upper (faceToΛ d J k) (partialWord_mem_upper p.parameters h J z)
  let B : Subalgebra K (Poly ↥(outRoots d J) K) :=
    { carrier := {q | ∃ (i : face d J) (x : A), x ∈ d.inducedSpace i.val ∧
        partialChart p.parameters J x = q}
      zero_mem' := ⟨0, 0, Submodule.zero_mem _, map_zero _⟩
      one_mem' := ⟨0, 1, inducedSpace_one, map_one _⟩
      algebraMap_mem' := fun c => ⟨0, algebraMap K A c, by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (inducedSpace_one (d := d)),
        (partialChart p.parameters J).commutes c⟩
      add_mem' := by
        rintro _ _ ⟨i, x, hx, rfl⟩ ⟨j, y, hy, rfl⟩
        refine ⟨i + j, x * p.topSection (faceToΛ d J j) + p.topSection (faceToΛ d J i) * y,
          Submodule.add_mem _ (inducedSpace_mul hx (topSection_mem_face J p j))
            (inducedSpace_mul (topSection_mem_face J p i) hy), ?_⟩
        rw [map_add, map_mul, map_mul, htop_chart, htop_chart, mul_one, one_mul]
      mul_mem' := by
        rintro _ _ ⟨i, x, hx, rfl⟩ ⟨j, y, hy, rfl⟩
        exact ⟨i + j, x * y, inducedSpace_mul hx hy, map_mul _ _ _⟩ }
  have hB_top : B = ⊤ := by
    obtain ⟨a, ha_mem, ha_tr, _⟩ := exists_face_trace_one J p h hr hc s hJ
    have hdir : Polar.Directions (fun i : outRoots d J => i.val) d.linearHeight :=
      { pos := fun i => p.positive _ (outLift d J i).property
        distinct := fun i j heq => Subtype.ext (by
          rcases le_total (d.height i.val) (d.height j.val) with hle | hle
          · exact hr.ray p.positive (outLift d J i).property (outLift d J j).property hle heq
          · exact (hr.ray p.positive (outLift d J j).property (outLift d J i).property hle heq.symm).symm) }
    apply Polar.generate_of_linear hdir B
    intro i
    have hEne : E_out p.parameters J i a ≠ 0 := by
      intro h0
      let S := (Finset.univ : Finset ↥(outRoots d J)).erase i
      have htop : word (E_out p.parameters J) Finset.univ.toList =
          word (E_out p.parameters J) S.toList * E_out p.parameters J i := by
        rw [← show word (E_out p.parameters J) [i] = E_out p.parameters J i from List.prod_singleton,
          ← word_append]
        symm
        apply hrel.top
        · exact List.nodup_append'.mpr ⟨S.nodup_toList, by simp,
            List.disjoint_singleton.mpr fun hi => Finset.notMem_erase i _ (Finset.mem_toList.mp hi)⟩
        · rw [List.toFinset_append, Finset.toList_toFinset, Finset.union_comm]
          exact Finset.insert_erase (Finset.mem_univ i)
      have htr0 : traceOpOut p.parameters J a = 0 := by
        rw [traceOpOut, htop, mul_apply_eq_comp, h0, map_zero]
      rw [ha_tr] at htr0
      exact one_ne_zero htr0
    -- Adapt axis_coeff + covariant_axis to partialChart
    have haxis_coeff : ∀ y : A,
        (partialChart p.parameters J y).coeff (Finsupp.single i 1) =
        G.regular (E_out p.parameters J i y) 1 := by
      intro y
      obtain ⟨q, hq, hd'⟩ := axis_derivative (partialChart p.parameters J y) 0 i
      have he : q = (p.parameters.root i.val (outLift d J i).property).plus.path.eval y := by
        apply Polynomial.funext
        intro t
        rw [hq, Pi.zero_apply, zero_add, partialChart_at, partialWord_update,
          ← Point.specializeAt_eval, Parameter.path_at]
        rfl
      rw [aeval_zero, Algebra.algebraMap_self_apply, constantCoeff_eq, coeff_pderiv,
        zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one] at hd'
      rw [← hd', he, E_out, RootGroups.E, parameter_value p.separates, inv_one,
        map_one G.regularL, one_apply_eq_self]
      rfl
    have hwit : ∃ y ∈ d.inducedSpace (deltaFace d J),
        (partialChart p.parameters J y).coeff (Finsupp.single i 1) ≠ 0 := by
      by_contra! hn
      apply hEne
      apply p.separates
      intro g
      have he := hn _ (d.inducedSpace_stable _ g⁻¹ _ ha_mem)
      rw [haxis_coeff, E_out, RootGroups.E, commute p.separates, G.regular_left, inv_inv,
        mul_one] at he
      rw [← G.regular_apply, E_out, RootGroups.E, he, map_zero]
    obtain ⟨z, hz, hz'⟩ := hwit
    obtain ⟨b, hb⟩ : ∃ b, (partialChart p.parameters J (d.regular_split.proj b z)).coeff
        (Finsupp.single i 1) ≠ 0 := by
      by_contra! hn
      apply hz'
      rw [← d.regular_split.sum_proj z, map_sum, MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun b _ => hn b
    let v := d.regular_split.proj b z
    let c := (partialChart p.parameters J v).coeff (Finsupp.single i 1)
    have hv := d.regular_split.proj_mem (fun t _ => d.inducedSpace_stable _ t) hz b
    have hw := d.regular_split.weight_proj b z
    let y := c⁻¹ • v
    have hy : y ∈ d.inducedSpace (deltaFace d J) := Submodule.smul_mem _ _ hv
    have heig : y ∈ d.weights.eig G.regularL b := Submodule.smul_mem _ _ hw
    have hcy : (partialChart p.parameters J y).coeff (Finsupp.single i 1) = 1 := by
      rw [show y = _ from rfl, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hb
    have hcov : Polar.Covariant (fun j : outRoots d J => j.val) (deltaFace d J - b)
        (partialChart p.parameters J y) := by
      intro t w
      rw [partialChart_at, partialChart_at, partialWord_torus, d.inducedSpace_value hy heig]
    have ht := hcov.support (mem_support_iff.mpr (hcy.trans_ne one_ne_zero))
    rw [Polar.weight_single, Nat.cast_one, one_smul] at ht
    refine ⟨partialChart p.parameters J y,
      ⟨⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩, y, hy, rfl⟩,
      hcy, ht.symm ▸ hcov⟩
  constructor
  · intro i
    obtain ⟨z, hz⟩ := partialCell_pure J p h hc hJ (i := i) (p.topSection_mem (faceToΛ d J i))
    rw [htop_chart i] at hz
    exact ⟨z, hz⟩
  · intro q
    have hq : q ∈ B := by rw [hB_top]; exact Algebra.mem_top
    obtain ⟨i, x, hx, rfl⟩ := hq
    exact ⟨i, partialCell_pure J p h hc hJ hx⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Left translation stabilizes `d.nabla a`. -/
theorem nabla_left {a : F.P} {f : G.Point K → K} (hf : f ∈ d.nabla a) (g : G.Point K) :
    (fun y => f (g⁻¹ * y)) ∈ d.nabla a := by
  obtain ⟨⟨x, hx⟩, hlow, htor⟩ := hf
  refine ⟨⟨G.regularL g x, by
    funext y
    change G.regular (G.regularL g x) y = f (g⁻¹ * y)
    rw [G.regular_left]
    exact congrFun hx (g⁻¹ * y)⟩,
    fun y u hu => by dsimp only; rw [← mul_assoc]; exact hlow (g⁻¹ * y) u hu,
    fun y t ht => by dsimp only; rw [← mul_assoc]; exact htor (g⁻¹ * y) t ht⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Left translation automorphism of `cartanFace d J` for `g : G.Point K`. -/
def faceLeftAct (g : G.Point K) : cartanFace d J →ₐ[K] cartanFace d J where
  toFun x := ⟨AddMonoidAlgebra.ofCoeff
    (x.val.coeff.mapRange (fun f y => f (g⁻¹ * y)) rfl),
    fun i => by
      change (Finsupp.mapRange (fun f y => f (g⁻¹ * y)) rfl x.val.coeff) i ∈ d.nabla i.val
      rw [Finsupp.mapRange_apply]
      exact nabla_left (x.property i) g⟩
  map_zero' := Indexed.ext _ fun _ => rfl
  map_one' := Indexed.ext _ fun i => by
    funext y
    change (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff i (g⁻¹ * y) =
      (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff i y
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hi : i = 0
    · rw [hi, Finsupp.single_eq_same]; rfl
    · rw [Finsupp.single_eq_of_ne hi]; rfl
  map_add' x y := Indexed.ext _ fun i => by
    funext w
    change (x.val + y.val).coeff i (g⁻¹ * w) =
      x.val.coeff i (g⁻¹ * w) + y.val.coeff i (g⁻¹ * w)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
  map_mul' x y := by
    let φ : cartanFace d J → cartanFace d J := fun z =>
      ⟨AddMonoidAlgebra.ofCoeff (z.val.coeff.mapRange (fun f w => f (g⁻¹ * w)) rfl),
        fun i => by
          change (Finsupp.mapRange (fun f w => f (g⁻¹ * w)) rfl z.val.coeff) i ∈ d.nabla i.val
          rw [Finsupp.mapRange_apply]
          exact nabla_left (z.property i) g⟩
    have hadd : ∀ a b : cartanFace d J, φ (a + b) = φ a + φ b := fun _ _ =>
      Indexed.ext _ fun _ => rfl
    have hsingle : ∀ (a : face d J) (w : (cartanFaceFamily d J).space a),
        φ ((cartanFaceFamily d J).incl a w) =
        (cartanFaceFamily d J).incl a ⟨fun z => w.val (g⁻¹ * z), nabla_left w.property g⟩ := by
      intro a w; apply Indexed.ext; intro k; funext z
      change (AddMonoidAlgebra.single a w.val).coeff k (g⁻¹ * z) =
        (AddMonoidAlgebra.single a (fun t => w.val (g⁻¹ * t))).coeff k z
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hka : k = a
      · rw [hka, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hka, Finsupp.single_eq_of_ne hka]; rfl
    change φ (x * y) = φ x * φ y
    induction x using (cartanFaceFamily d J).induction with
    | zero => rw [zero_mul]; apply Indexed.ext; intro i; funext w; simp [φ]
    | add x₁ x₂ ih₁ ih₂ => rw [add_mul, hadd, ih₁, ih₂, ← add_mul, hadd]
    | hom i u =>
      induction y using (cartanFaceFamily d J).induction with
      | zero => rw [mul_zero]; apply Indexed.ext; intro k; funext w; simp [φ]
      | add y₁ y₂ ih₁ ih₂ => rw [mul_add, hadd, ih₁, ih₂, ← mul_add, hadd]
      | hom j v =>
        rw [(cartanFaceFamily d J).incl_mul, hsingle, hsingle, hsingle,
          (cartanFaceFamily d J).incl_mul]
        rfl
  commutes' c := Indexed.ext _ fun i => by
    funext w
    change (algebraMap K (AddMonoidAlgebra (G.Point K → K) (face d J)) c).coeff i (g⁻¹ * w) =
      (algebraMap K (AddMonoidAlgebra (G.Point K → K) (face d J)) c).coeff i w
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.coeff_single]
    by_cases hi : i = 0
    · rw [hi, Finsupp.single_eq_same]; rfl
    · rw [Finsupp.single_eq_of_ne hi]; rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceLeftAct_coeff (g : G.Point K) (x : cartanFace d J) (i : face d J) (y : G.Point K) :
    (faceLeftAct J g x).val.coeff i y = x.val.coeff i (g⁻¹ * y) := rfl

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceLeftAct_mul (g h : G.Point K) (x : cartanFace d J) :
    faceLeftAct J (g * h) x = faceLeftAct J g (faceLeftAct J h x) := by
  apply Indexed.ext; intro i; funext y
  rw [faceLeftAct_coeff, faceLeftAct_coeff, faceLeftAct_coeff, mul_inv_rev, mul_assoc]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceLeftAct_one (x : cartanFace d J) : faceLeftAct J 1 x = x := by
  apply Indexed.ext; intro i; funext y
  rw [faceLeftAct_coeff, inv_one, one_mul]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem faceLeftAct_asFunction (sep : G.separating) (g : G.Point K) (x : cartanFace d J) :
    faceAsFunction d J sep (faceLeftAct J g x) = G.regularL g (faceAsFunction d J sep x) := by
  apply regular_injective sep
  induction x using (cartanFaceFamily d J).induction with
  | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
  | hom i u =>
    have h1 : faceLeftAct J g ((cartanFaceFamily d J).incl i u) =
        (cartanFaceFamily d J).incl i ⟨fun y => u.val (g⁻¹ * y), nabla_left u.property g⟩ := by
      apply Indexed.ext; intro k; funext y
      rw [faceLeftAct_coeff]
      change (AddMonoidAlgebra.single i u.val).coeff k (g⁻¹ * y) =
        (AddMonoidAlgebra.single i (fun z => u.val (g⁻¹ * z))).coeff k y
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hki : k = i
      · rw [hki, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hki]; rfl
    rw [h1, faceAsFunction_incl]
    funext y
    rw [G.regular_left, faceAsFunction_incl]

/-- Partial-cell Cartier operator `h_J.op` is `G`-equivariant for `faceLeftAct`. -/
theorem partialOp_equivariant [IsDomain A] (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth)
    (hJ : OppositionStable d J) (g : G.Point K) (x : cartanFace d J) :
    let hst := partialCell_stable J p h hr hc s hJ
    hst.op (faceLeftAct J g x) = faceLeftAct J g (hst.op x) := by
  intro hst
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩
  have hcomm_out : ∀ (l : List ↥(outRoots d J)) (y : A),
      word (E_out p.parameters J) l (G.regularL g y) =
      G.regularL g (word (E_out p.parameters J) l y) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro y
      change E_out p.parameters J i (word (E_out p.parameters J) l (G.regularL g y)) =
        G.regularL g (E_out p.parameters J i (word (E_out p.parameters J) l y))
      rw [ih, E_out, RootGroups.E, commute p.separates]
  have hkey_pure : ∀ (i : face d J) (u : (cartanFaceFamily d J).space (key δ i)),
      let v := (cartanFaceFamily d J).component i (hst.op ((cartanFaceFamily d J).incl (key δ i) u))
      (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl i v)) ^ 2 =
      traceOpOut p.parameters J (faceAsFunction d J p.separates ((cartanFaceFamily d J).incl (key δ i) u)) := by
    intro i u v
    apply partialChart_injective J p.parameters h hc p.separates
      (hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1)
      (by
        rw [pow_two]
        exact inducedSpace_mul (faceAsFunction_mem d J p.separates i v)
          (faceAsFunction_mem d J p.separates i v))
      (by
        obtain ⟨y, hy, hy2⟩ := traceOut_root J p.parameters h hc p.separates s hr p.opposes hJ
          (face_subset_faceLattice d J i.property) (faceAsFunction_mem d J p.separates (key δ i) u)
        rw [← hy2, pow_two]; exact inducedSpace_mul hy hy)
      (fun α hα => by rw [add_pair, i.property.2 α hα, add_zero])
    rw [map_pow, traceOut_on_chart J p.parameters h p.separates hJ.1]
    congr 1
    dsimp only [v]
    refine (hst.read_op ((cartanFaceFamily d J).incl (key δ i) u) i).trans ?_
    apply congrArg (cartier K ↥(outRoots d J))
    change (partialCell J p h hc hJ).res (key δ i)
      ((cartanFaceFamily d J).component (key δ i) ((cartanFaceFamily d J).incl (key δ i) u)) = _
    rw [IndexedAlgebra.component_incl]
    rfl
  induction x using (cartanFaceFamily d J).induction with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | hom j u =>
    have hact_incl : faceLeftAct J g ((cartanFaceFamily d J).incl j u) =
        (cartanFaceFamily d J).incl j ⟨fun y => u.val (g⁻¹ * y), nabla_left u.property g⟩ := by
      apply Indexed.ext; intro k; funext y
      rw [faceLeftAct_coeff]
      change (AddMonoidAlgebra.single j u.val).coeff k (g⁻¹ * y) =
        (AddMonoidAlgebra.single j (fun z => u.val (g⁻¹ * z))).coeff k y
      rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      by_cases hkj : k = j
      · rw [hkj, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hkj, Finsupp.single_eq_of_ne hkj]; rfl
    by_cases hj : ∃ i, j = key δ i
    · obtain ⟨i, rfl⟩ := hj
      let u' : (cartanFaceFamily d J).space (key δ i) :=
        ⟨fun y => u.val (g⁻¹ * y), nabla_left u.property g⟩
      have hL := hst.on_pure ((partialCell J p h hc hJ).incl (key δ i) u')
      have hR := hst.on_pure ((partialCell J p h hc hJ).incl (key δ i) u)
      obtain ⟨vL, hvL_eq, _⟩ := hL
      obtain ⟨vR, hvR_eq, _⟩ := hR
      rw [hact_incl]
      have hvL_comp : vL = (cartanFaceFamily d J).component i
          (hst.op ((cartanFaceFamily d J).incl (key δ i) u')) := by
        rw [hvL_eq, IndexedAlgebra.component_incl]
      have hvR_comp : vR = (cartanFaceFamily d J).component i
          (hst.op ((cartanFaceFamily d J).incl (key δ i) u)) := by
        rw [hvR_eq, IndexedAlgebra.component_incl]
      apply faceAsFunction_injective d J p.separates
      have hsq_inj : ∀ x₁ x₂ : A, x₁ ^ 2 = x₂ ^ 2 → x₁ = x₂ := by
        intro x₁ x₂ hsq
        have h2a : ∀ z : A, z + z = 0 := fun z => by
          rw [← one_smul K z, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
        have hsum0 : (x₁ + x₂) ^ 2 = 0 := by
          have : (x₁ + x₂) ^ 2 = x₁ ^ 2 + (x₁ * x₂ + x₁ * x₂) + x₂ ^ 2 := by ring
          rw [this, h2a, add_zero, hsq, h2a]
        have hadd0 : x₁ + x₂ = 0 := mul_self_eq_zero.mp (by rwa [← pow_two])
        calc x₁ = x₁ + (x₂ + x₂) := by rw [h2a, add_zero]
          _ = (x₁ + x₂) + x₂ := by rw [add_assoc]
          _ = x₂ := by rw [hadd0, zero_add]
      apply hsq_inj
      have hreg_pow : ∀ w : A, (G.regularL g w) ^ 2 = G.regularL g (w ^ 2) := fun w =>
        (map_pow (Arc.leftPull g) w 2).symm
      rw [hvL_eq, hvR_eq, faceLeftAct_asFunction, hvL_comp, hvR_comp, hreg_pow,
        hkey_pure i u', hkey_pure i u, traceOpOut, ← hcomm_out, ← faceLeftAct_asFunction, hact_incl]
    · rw [hact_incl, hst.off_pure ((partialCell J p h hc hJ).incl j _) hj,
        hst.off_pure ((partialCell J p h hc hJ).incl j u) hj, map_zero]

/-- Valuative integrality on the partial cell: `a_J` is integral over `K[G · z_J]`, hence some
power `a_J ^ N` lies in `Ideal.span {faceLeftAct g z_J | g : G.Point K}`. -/
theorem a_J_pow_mem_span_translates [IsDomain A] (p : d.OrdinaryData) (h : p.parameters.RootSpaces)
    (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (hJ : OppositionStable d J)
    {a : A} (ha : a ∈ d.inducedSpace (deltaFace d J)) :
    let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩
    let zJ : cartanFace d J :=
      (cartanFaceFamily d J).incl δ ⟨G.regular (p.topSection (faceToΛ d J δ)), topSection_mem_face J p δ⟩
    let aJ : cartanFace d J := (cartanFaceFamily d J).incl δ ⟨G.regular a, ha⟩
    ∃ N : ℕ, aJ ^ N ∈ Ideal.span (Set.range fun g : G.Point K => faceLeftAct J g zJ) := by
  intro δ zJ aJ
  let S : Subalgebra K (cartanFace d J) :=
    Algebra.adjoin K (Set.range fun g : G.Point K => faceLeftAct J g zJ)
  -- Step 1: Show aJ is integral over S via Valuative.integral in FractionRing A
  have hint : IsIntegral S aJ := by
    let L := FractionRing A
    let embL : A →ₐ[K] L := IsScalarTower.toAlgHom K A L
    have hembL : Function.Injective embL := IsFractionRing.injective A L
    let f : cartanFace d J →ₐ[K] L := embL.comp (faceAsFunction d J p.separates)
    have hf : Function.Injective f := hembL.comp (faceAsFunction_injective d J p.separates)
    let := (f.comp S.val).toRingHom.toAlgebra
    let : IsScalarTower K S L :=
      IsScalarTower.of_algebraMap_eq fun c => ((f.comp S.val).commutes c).symm
    apply RingHom.IsIntegralElem.of_map (g := f.toRingHom) hf
    change IsIntegral S (f aJ)
    apply Valuative.integral
    intro V hv
    let V0 : Subalgebra K L := V.restrictScalars K
    have hV_trans : ∀ g : G.Point K, embL (Arc.leftPull g (p.topSection (faceToΛ d J δ))) ∈ V0 := by
      intro g
      have hmem : faceLeftAct J g zJ ∈ S := Algebra.subset_adjoin ⟨g, rfl⟩
      have h1 := V.algebraMap_mem ⟨faceLeftAct J g zJ, hmem⟩
      change f (faceLeftAct J g zJ) ∈ V0 at h1
      have h2 : faceAsFunction d J p.separates (faceLeftAct J g zJ) =
          Arc.leftPull g (p.topSection (faceToΛ d J δ)) := by
        rw [faceLeftAct_asFunction]
        have hz : faceAsFunction d J p.separates zJ = p.topSection (faceToΛ d J δ) :=
          faceAsFunction_of_mem d J p.separates (i := δ) (p.topSection_mem (faceToΛ d J δ))
        rw [hz]
        rfl
      rwa [show f (faceLeftAct J g zJ) = embL (faceAsFunction d J p.separates (faceLeftAct J g zJ)) from rfl,
        h2] at h1
    obtain ⟨g, hg⟩ := translate_maximum embL hembL V0 hv (p.topSection_ne (faceToΛ d J δ)) G
    let k : A →ₐ[K] L := embL.comp (Arc.leftPull g)
    have hk : Function.Injective k := hembL.comp (Arc.leftPull_injective g)
    -- Partial pairs subalgebra of Poly (outRoots d J) K × L
    let htop_chart : ∀ i : face d J,
        partialChart p.parameters J (p.topSection (faceToΛ d J i)) = 1 := fun i => by
      apply Polar.polynomial_ext; intro z
      rw [partialChart_at, map_one]
      exact p.topSection_at_upper (faceToΛ d J i) (partialWord_mem_upper p.parameters h J z)
    let pairsJ : Subalgebra K ((Poly ↥(outRoots d J) K) × L) :=
      { carrier := {w | ∃ (i : face d J) (x : A), x ∈ d.inducedSpace i.val ∧
          partialChart p.parameters J x = w.1 ∧
          k x = w.2 * k (p.topSection (faceToΛ d J i))}
        one_mem' := ⟨0, 1, inducedSpace_one, map_one _, by
          change k 1 = 1 * _; rw [map_zero, p.topSection_zero, map_one, one_mul]⟩
        zero_mem' := ⟨0, 0, Submodule.zero_mem _, map_zero _, by rw [map_zero, Prod.snd_zero, zero_mul]⟩
        algebraMap_mem' := fun c => ⟨0, algebraMap K A c, by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ (inducedSpace_one (d := d)),
          (partialChart p.parameters J).commutes c, by
          change k _ = algebraMap K L c * _
          rw [map_zero, p.topSection_zero, map_one, mul_one, k.commutes]⟩
        mul_mem' := by
          rintro u v ⟨i, x, hx, ex, fx⟩ ⟨j, y, hy, ey, fy⟩
          refine ⟨i + j, x * y, inducedSpace_mul hx hy, ?_, ?_⟩
          · rw [map_mul, ex, ey, Prod.fst_mul]
          · rw [map_mul, fx, fy, Prod.snd_mul, map_add, ← p.topSection_mul, map_mul]; ring
        add_mem' := by
          rintro u v ⟨i, x, hx, ex, fx⟩ ⟨j, y, hy, ey, fy⟩
          refine ⟨i + j, x * p.topSection (faceToΛ d J j) + p.topSection (faceToΛ d J i) * y,
            Submodule.add_mem _ (inducedSpace_mul hx (topSection_mem_face J p j))
              (inducedSpace_mul (topSection_mem_face J p i) hy), ?_, ?_⟩
          · rw [map_add, map_mul, map_mul, ex, ey, htop_chart, htop_chart, mul_one, one_mul, Prod.fst_add]
          · rw [map_add, map_mul, map_mul, fx, fy, Prod.snd_add, map_add, ← p.topSection_mul, map_mul]
            ring }
    let fstJ : pairsJ →ₐ[K] Poly ↥(outRoots d J) K := (AlgHom.fst K _ _).comp pairsJ.val
    let sndJ : pairsJ →ₐ[K] L := (AlgHom.snd K _ _).comp pairsJ.val
    have hdenom : ∀ i : face d J, k (p.topSection (faceToΛ d J i)) ≠ 0 := fun i =>
      (map_ne_zero_iff k hk).mpr (p.topSection_ne _)
    have hfst_inj : Function.Injective fstJ := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨⟨u, v⟩, i, x, hx, hu, he⟩ hz
      change u = 0 at hz
      have hx0 := partialChart_detect J p.parameters h hc p.separates
        (hJ.1.trans fun _ hα => (mem_simpleRoots.mp hα).1) hx i.property.2 (hu.trans hz)
      change k x = v * k (p.topSection (faceToΛ d J i)) at he
      rw [hx0, map_zero] at he
      exact Subtype.ext (Prod.ext hz ((mul_eq_zero.mp he.symm).resolve_right (hdenom i)))
    let ratioJ {i : face d J} {x : A} (hx : x ∈ d.inducedSpace i.val) : pairsJ :=
      ⟨(partialChart p.parameters J x, k x / k (p.topSection (faceToΛ d J i))),
        i, x, hx, rfl, (div_mul_cancel₀ _ (hdenom i)).symm⟩
    have hratio_mem : k (Arc.leftPull g⁻¹ a) / k (p.topSection (faceToΛ d J δ)) ∈ V0 := by
      refine Valuative.transfer fstJ hfst_inj sndJ V0 hv ?_
        (ratioJ (i := δ) (d.inducedSpace_stable _ g⁻¹ _ ha))
      -- Finite over test sections on outRoots d J
      let m (i : outRoots d J) : ℕ := (Lattice.pair δ.val (d.coroot i.val)).toNat
      have hm_pos : ∀ i : outRoots d J, 0 < m i := fun i => by
        have hpos : 0 < Lattice.pair δ.val (d.coroot i.val) :=
          deltaFace_pair_pos h.support hr p.opposes hJ i.property
        unfold m; omega
      have hm_eq : ∀ i : outRoots d J, (m i : ℤ) = Lattice.pair δ.val (d.coroot i.val) := fun i =>
        Int.toNat_of_nonneg (deltaFace_pair_pos h.support hr p.opposes hJ i.property).le
      have hdir : Polar.Directions (fun i : outRoots d J => i.val) d.linearHeight :=
        { pos := fun i => p.positive _ (outLift d J i).property
          distinct := fun i j heq => Subtype.ext (by
            rcases le_total (d.height i.val) (d.height j.val) with hle | hle
            · exact hr.ray p.positive (outLift d J i).property (outLift d J j).property hle heq
            · exact (hr.ray p.positive (outLift d J j).property (outLift d J i).property hle heq.symm).symm) }
      refine Polar.finite_of_axes hdir m hm_pos
        (fun i => partialChart p.parameters J (p.sectionData.testSection (faceToΛ d J δ) (outLift d J i)))
        (fun i => ?_) (fun i => ?_) _ (fun i => ?_)
      · rw [hm_eq i]
        intro t z
        let rt := p.parameters.root i.val (outLift d J i).property
        have hw : p.sectionData.testSection (faceToΛ d J δ) (outLift d J i) ∈
            d.weights.eig G.regularL (d.rootReflection i.val δ.val) :=
          rt.implements.weight (p.topSection_high (faceToΛ d J δ)).1
        rw [partialChart_at, partialChart_at, partialWord_torus,
          d.inducedSpace_value (p.sectionData.testSection_mem (faceToΛ d J δ) (outLift d J i)) hw,
          faceToΛ_val, reflection_apply, sub_sub_cancel]
      · let rt := p.parameters.root i.val (outLift d J i).property
        rw [partialChart_at, partialWord_axis, SectionData.testSection, G.regular_left, Root.inv]
        have hvv := (d.mem_inducedSpace.mp (p.topSection_mem (faceToΛ d J δ))).2.1 1
          (rt.minus.u 1) (rt.negative 1)
        rw [one_mul, rt.minus.involution, p.topSection_one, rt.gauss_one, mul_assoc] at hvv
        have ht := p.topSection_upper (faceToΛ d J δ) (rt.positive 1) (rt.n * rt.plus.u 1)
        rw [rt.plus.involution] at ht
        exact ht.symm.trans hvv
      · refine ⟨ratioJ (i := δ) (p.sectionData.testSection_mem (faceToΛ d J δ) (outLift d J i)), ?_, rfl⟩
        change k (p.sectionData.testSection (faceToΛ d J δ) (outLift d J i)) /
          k (p.topSection (faceToΛ d J δ)) ∈ V0
        have he := hg (g * (p.parameters.root i.val (outLift d J i).property).n)
        rw [Arc.leftPull_mul, AlgHom.comp_apply] at he
        exact he
    have hmul := V0.mul_mem hratio_mem (hV_trans g)
    change k (Arc.leftPull g⁻¹ a) / k (p.topSection (faceToΛ d J δ)) *
      k (p.topSection (faceToΛ d J δ)) ∈ V0 at hmul
    rw [div_mul_cancel₀ _ (hdenom δ)] at hmul
    change embL (Arc.leftPull g (Arc.leftPull g⁻¹ a)) ∈ V0 at hmul
    rw [← AlgHom.comp_apply (Arc.leftPull g), ← Arc.leftPull_mul, mul_inv_cancel,
      Arc.leftPull_one, AlgHom.id_apply] at hmul
    have hfa : f aJ = embL a := by
      change embL (faceAsFunction d J p.separates aJ) = embL a
      rw [faceAsFunction_of_mem d J p.separates (i := δ) ha]
    rwa [← hfa] at hmul
  -- Step 2: Extract the weight-(n • δ) homogeneous component of the monic integral equation!
  obtain ⟨P, hPmonic, hPeval⟩ := hint
  let I : Ideal (cartanFace d J) :=
    Ideal.span (Set.range fun g : G.Point K => faceLeftAct J g zJ)
  -- Every c ∈ S has all positive-weight components (weight ≠ 0) in I
  have hS_pos : ∀ c : S, ∀ i : face d J, i ≠ 0 →
      (cartanFaceFamily d J).incl i ((cartanFaceFamily d J).component i c.val) ∈ I := by
    intro ⟨c, hcS⟩
    induction hcS using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      intro i _
      by_cases hi : i = δ
      · subst hi
        have hcomp : (cartanFaceFamily d J).incl δ
            ((cartanFaceFamily d J).component δ (faceLeftAct J g zJ)) = faceLeftAct J g zJ := by
          apply Indexed.ext; intro k; funext y
          rw [faceLeftAct_coeff]
          change (AddMonoidAlgebra.single δ (fun w => (zJ.val.coeff δ) (g⁻¹ * w))).coeff k y =
            (zJ.val.coeff k) (g⁻¹ * y)
          rw [AddMonoidAlgebra.coeff_single]
          change (Finsupp.single δ (fun w => zJ.val.coeff δ (g⁻¹ * w)) k) y =
            (AddMonoidAlgebra.single δ (G.regular (p.topSection (faceToΛ d J δ)))).coeff k (g⁻¹ * y)
          rw [AddMonoidAlgebra.coeff_single]
          by_cases hk : k = δ
          · rw [hk, Finsupp.single_eq_same, Finsupp.single_eq_same]
            change (AddMonoidAlgebra.single δ (G.regular (p.topSection (faceToΛ d J δ)))).coeff δ (g⁻¹ * y) = _
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne hk, Finsupp.single_eq_of_ne hk]; rfl
        rw [hcomp]
        exact Ideal.subset_span ⟨g, rfl⟩
      · have h0 : (cartanFaceFamily d J).component i (faceLeftAct J g zJ) = 0 := by
          apply Subtype.ext; funext y
          change (faceLeftAct J g zJ).val.coeff i y = 0
          rw [faceLeftAct_coeff]
          change (AddMonoidAlgebra.single δ (G.regular (p.topSection (faceToΛ d J δ)))).coeff i (g⁻¹ * y) = 0
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hi]; rfl
        rw [h0, map_zero]
        exact I.zero_mem
    | algebraMap c =>
      intro i hi
      have h0 : (cartanFaceFamily d J).component i (algebraMap K (cartanFace d J) c) = 0 := by
        apply Subtype.ext
        change (algebraMap K (AddMonoidAlgebra (G.Point K → K) (face d J)) c).coeff i = 0
        rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hi]
      rw [h0, map_zero]
      exact I.zero_mem
    | add x y _ _ ihx ihy =>
      intro i hi
      rw [map_add, map_add]
      exact I.add_mem (ihx i hi) (ihy i hi)
    | mul x y _ _ ihx ihy =>
      intro i hi
      have hprod : (cartanFaceFamily d J).incl i ((cartanFaceFamily d J).component i (x * y)) =
          ∑ a ∈ x.val.coeff.support, ∑ b ∈ y.val.coeff.support,
            if a + b = i then
              (cartanFaceFamily d J).incl a ((cartanFaceFamily d J).component a x) *
              (cartanFaceFamily d J).incl b ((cartanFaceFamily d J).component b y)
            else 0 := by
        apply Indexed.ext; intro k
        rw [Indexed.coeff_total]
        change (AddMonoidAlgebra.single i ((x.val * y.val).coeff i)).coeff k =
          ∑ a ∈ x.val.coeff.support, (∑ b ∈ y.val.coeff.support,
            (if a + b = i then
              (cartanFaceFamily d J).incl a ((cartanFaceFamily d J).component a x) *
              (cartanFaceFamily d J).incl b ((cartanFaceFamily d J).component b y)
            else 0 : cartanFace d J)).val.coeff k
        simp_rw [Indexed.coeff_total]
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hki : k = i
        · subst hki
          rw [Finsupp.single_eq_same, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finsupp.sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a + b = k
          · rw [ite_eq_left hab, ite_eq_left hab, (cartanFaceFamily d J).incl_mul]
            change _ = (AddMonoidAlgebra.single (a + b) (x.val.coeff a * y.val.coeff b)).coeff k
            rw [hab, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          · rw [ite_eq_right hab, ite_eq_right hab]; rfl
        · rw [Finsupp.single_eq_of_ne hki]
          symm
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hab : a + b = i
          · rw [ite_eq_left hab, (cartanFaceFamily d J).incl_mul]
            have hne : k ≠ a + b := fun e => hki (e.trans hab)
            change (AddMonoidAlgebra.single (a + b) _).coeff k = 0
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
          · rw [ite_eq_right hab]; rfl
      rw [hprod]
      refine I.sum_mem fun a _ => I.sum_mem fun b _ => ?_
      split
      · next hab =>
          by_cases ha0 : a = 0
          · have hb0 : b ≠ 0 := fun hb => hi (by rw [← hab, ha0, hb, add_zero])
            exact I.mul_mem_left _ (ihy b hb0)
          · exact I.mul_mem_right _ (ihx a ha0)
      · exact I.zero_mem
  -- Take weight-(P.natDegree • δ) component of P.eval₂ S.val aJ = 0
  let n := P.natDegree
  have haJ_pow : ∀ k : ℕ, ∀ m : face d J,
      (aJ ^ k).val.coeff m = (AddMonoidAlgebra.single (k • δ) (G.regular (a ^ k))).coeff m := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [pow_zero, zero_smul, pow_zero, map_one]
      rfl
    | succ k ih =>
      intro m
      rw [pow_succ, succ_nsmul, pow_succ, map_mul]
      change ((aJ ^ k).val * AddMonoidAlgebra.single δ (G.regular a)).coeff m =
        (AddMonoidAlgebra.single (k • δ + δ) (G.regular (a ^ k) * G.regular a)).coeff m
      have h1 : (aJ ^ k).val = AddMonoidAlgebra.single (k • δ) (G.regular (a ^ k)) :=
        AddMonoidAlgebra.ext (Finsupp.ext ih)
      rw [h1, AddMonoidAlgebra.single_mul_single]
  have hcomp_mul : ∀ (c : cartanFace d J) (k : ℕ), k ≤ n →
      (cartanFaceFamily d J).incl (n • δ)
        ((cartanFaceFamily d J).component (n • δ) (c * aJ ^ k)) =
      (cartanFaceFamily d J).incl ((n - k) • δ)
        ((cartanFaceFamily d J).component ((n - k) • δ) c) * aJ ^ k := by
    intro c k hkn
    have hadd : (n - k) • δ + k • δ = n • δ := by rw [← add_nsmul, Nat.sub_add_cancel hkn]
    have haJk : (aJ ^ k).val = AddMonoidAlgebra.single (k • δ) (G.regular (a ^ k)) :=
      AddMonoidAlgebra.ext (Finsupp.ext (haJ_pow k))
    apply Indexed.ext; intro m
    change (AddMonoidAlgebra.single (n • δ) ((c.val * (aJ ^ k).val).coeff (n • δ))).coeff m =
      (AddMonoidAlgebra.single ((n - k) • δ) (c.val.coeff ((n - k) • δ)) * (aJ ^ k).val).coeff m
    rw [haJk, AddMonoidAlgebra.single_mul_single, hadd,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases hm : m = n • δ
    · subst hm
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      by_cases hmem : (n - k) • δ ∈ c.val.coeff.support
      · rw [Finset.sum_eq_single_of_mem ((n - k) • δ) hmem]
        · change (Finsupp.single (k • δ) (G.regular (a ^ k))).sum _ = _
          rw [Finsupp.sum_single_index (by simp), ite_eq_left hadd]
        · intro b _ hne
          change (Finsupp.single (k • δ) (G.regular (a ^ k))).sum _ = 0
          rw [Finsupp.sum_single_index (by simp)]
          have hne' : b + k • δ ≠ n • δ := fun heq => hne (add_right_cancel (heq.trans hadd.symm))
          exact ite_eq_right hne'
      · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
        refine Finset.sum_eq_zero fun b hb => ?_
        change (Finsupp.single (k • δ) (G.regular (a ^ k))).sum _ = 0
        rw [Finsupp.sum_single_index (by simp)]
        have hne : b ≠ (n - k) • δ := fun e => hmem (e ▸ hb)
        exact ite_eq_right fun heq => hne (add_right_cancel (heq.trans hadd.symm))
    · rw [Finsupp.single_eq_of_ne hm, Finsupp.single_eq_of_ne hm]
  -- Apply component (n • δ) to hPeval
  have heval0 : (cartanFaceFamily d J).incl (n • δ)
      ((cartanFaceFamily d J).component (n • δ) (Polynomial.aeval aJ P)) = 0 := by
    have : Polynomial.aeval aJ P = 0 := hPeval
    rw [this, map_zero, map_zero]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hPmonic.coeff_natDegree,
    one_smul, map_add, map_add, map_sum, map_sum] at heval0
  have hlead : (cartanFaceFamily d J).incl (n • δ)
      ((cartanFaceFamily d J).component (n • δ) (aJ ^ n)) = aJ ^ n := by
    apply Indexed.ext; intro m
    change (AddMonoidAlgebra.single (n • δ) ((aJ ^ n).val.coeff (n • δ))).coeff m = (aJ ^ n).val.coeff m
    rw [haJ_pow n, haJ_pow n, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]
  rw [hlead] at heval0
  refine ⟨n, ?_⟩
  by_cases hδ0 : δ = 0
  · -- If δ = 0, then a ∈ ∇(0) = K, zJ = 1 ∈ I, so I = ⊤!
    have hz1 : zJ = 1 := by
      apply Indexed.ext; intro m
      have htop1 : G.regular (p.topSection (faceToΛ d J δ)) = 1 := by
        rw [hδ0, map_zero, p.topSection_zero, map_one]
      change (AddMonoidAlgebra.single δ (G.regular (p.topSection (faceToΛ d J δ)))).coeff m =
        (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff m
      rw [htop1, hδ0]
    have h1I : (1 : cartanFace d J) ∈ I := by
      have : faceLeftAct J 1 zJ ∈ I := Ideal.subset_span ⟨1, rfl⟩
      rwa [faceLeftAct_one, hz1] at this
    change aJ ^ n ∈ I
    rw [Ideal.eq_top_of_isUnit_mem I h1I isUnit_one]
    exact Submodule.mem_top
  · have hrest : ∑ k ∈ Finset.range n,
        (cartanFaceFamily d J).incl (n • δ)
          ((cartanFaceFamily d J).component (n • δ) (P.coeff k • aJ ^ k)) ∈ I := by
      refine I.sum_mem fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [Algebra.smul_def, hcomp_mul _ k hkn.le]
      have hne0 : (n - k) • δ ≠ 0 := by
        intro h0
        apply hδ0
        apply Subtype.ext
        funext j
        have hj := congrFun (congrArg (Subtype.val : face d J → F.P) h0) j
        have hval : ((n - k) • δ).val = (n - k) • δ.val := rfl
        rw [hval, Pi.smul_apply, nsmul_eq_mul] at hj
        change ((n - k : ℕ) : ℤ) * δ.val j = 0 at hj
        exact (mul_eq_zero.mp hj).resolve_left (by omega)
      exact I.mul_mem_right _ (hS_pos (P.coeff k) ((n - k) • δ) hne0)
    have hneg : aJ ^ n = -(∑ k ∈ Finset.range n,
        (cartanFaceFamily d J).incl (n • δ)
          ((cartanFaceFamily d J).component (n • δ) (P.coeff k • aJ ^ k))) :=
      eq_neg_of_add_eq_zero_right heval0
    rw [hneg]
    exact I.neg_mem hrest

/-- Core reachability step: `Reaches hst.op zJ` for the partial-cell Cartier operator on
`cartanFace d J`, parameterized directly by `OrdinaryData` so the proof stays compact. -/
theorem reaches_face_top [IsDomain A] [IsDomain (cartanFace d J)] (p : d.OrdinaryData)
    (h : p.parameters.RootSpaces) (hr : d.NoDouble) (hc : F.T.SelfCentralizing) (s : G.Smooth)
    (hJ : OppositionStable d J) :
    let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩
    let zJ : cartanFace d J :=
      (cartanFaceFamily d J).incl δ ⟨G.regular (p.topSection (faceToΛ d J δ)), topSection_mem_face J p δ⟩
    let hst := partialCell_stable J p h hr hc s hJ
    Reaches hst.op zJ := by
  intro δ zJ hst
  let : CharP (cartanFace d J) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (cartanFace d J)) 2 (by decide)
  have hzJ_pure : (partialCell J p h hc hJ).Pure δ zJ 1 := by
    refine ⟨_, rfl, ?_⟩
    rw [partialCell_res J p h hc hJ (i := δ) (topSection_mem_face J p δ)]
    apply Polar.polynomial_ext; intro z
    rw [partialChart_at, map_one]
    exact p.topSection_at_upper _ (partialWord_mem_upper p.parameters h J z)
  obtain ⟨a, ha_mem, _, ha_cart⟩ := exists_face_trace_one J p h hr hc s hJ
  let aJ : cartanFace d J := (cartanFaceFamily d J).incl δ ⟨G.regular a, ha_mem⟩
  have haJ_pure : (partialCell J p h hc hJ).Pure δ aJ (partialChart p.parameters J a) :=
    ⟨_, rfl, partialCell_res J p h hc hJ (i := δ) ha_mem⟩
  have haJ_one : hst.op aJ = 1 := by
    have he : (partialCell J p h hc hJ).Pure (key δ 0) aJ (partialChart p.parameters J a) := by
      simpa only [key, add_zero] using haJ_pure
    have hm := hst.on_pure he
    rw [ha_cart] at hm
    exact hm.unique (partialCell J p h hc hJ).unit
  by_cases hδ0 : δ = 0
  · have hz1 : zJ = 1 := by
      apply Indexed.ext; intro m
      have htop1 : G.regular (p.topSection (faceToΛ d J δ)) = 1 := by
        rw [hδ0, map_zero, p.topSection_zero, map_one]
      change (AddMonoidAlgebra.single δ (G.regular (p.topSection (faceToΛ d J δ)))).coeff m =
        (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff m
      rw [htop1, hδ0]
    exact ⟨0, 1, by rw [iterate_zero, hz1, mul_one]⟩
  let J0 : Ideal (cartanFace d J) :=
    { carrier := {u | ∀ (n : ℕ) (v : cartanFace d J), (iterate hst.op n (u * v)).val.coeff 0 = 0}
      zero_mem' := fun n v => by
        rw [zero_mul]
        have h0 : ∀ k, iterate hst.op k 0 = 0 := fun k => by
          induction k with | zero => rfl | succ k ih => rw [iterate_succ, ih, map_zero]
        rw [h0]; rfl
      add_mem' := fun {u₁ u₂} hu₁ hu₂ n v => by
        have hlin : ∀ k (x y : cartanFace d J), iterate hst.op k (x + y) =
            iterate hst.op k x + iterate hst.op k y := fun k x y => by
          induction k with
          | zero => rfl
          | succ k ih => rw [iterate_succ, iterate_succ, iterate_succ, ih, map_add]
        rw [add_mul, hlin]
        change ((iterate hst.op n (u₁ * v)).val + (iterate hst.op n (u₂ * v)).val).coeff 0 = 0
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hu₁ n v, hu₂ n v, add_zero]
      smul_mem' := fun r u hu n v => by
        change (iterate hst.op n ((r * u) * v)).val.coeff 0 = 0
        rw [mul_comm r u, mul_assoc]
        exact hu n (r * v) }
  have hJ0_sq : ∀ {u : cartanFace d J}, u ^ 2 ∈ J0 → u ∈ J0 := by
    intro u hu n v
    have hiter_succ : ∀ k (y : cartanFace d J), iterate hst.op (k + 1) y = iterate hst.op k (hst.op y) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro y; rw [iterate_succ, ih, iterate_succ]
    have hv : hst.op (v ^ 2 * aJ) = v := by
      have hfl := hst.linear
      rw [show (v ^ 2) = v ^ (2 ^ 1) from by norm_num, hfl, haJ_one, mul_one]
    have heq : iterate hst.op n (u * v) = iterate hst.op (n + 1) (u ^ 2 * (v ^ 2 * aJ)) := by
      rw [hiter_succ]
      have hfl := hst.linear
      have h1 : hst.op (u ^ 2 * (v ^ 2 * aJ)) = u * hst.op (v ^ 2 * aJ) := by
        rw [show u ^ 2 = u ^ (2 ^ 1) from by norm_num, hfl]
      rw [h1, hv]
    rw [heq]
    exact hu (n + 1) (v ^ 2 * aJ)
  have hJ0_pow : ∀ {u : cartanFace d J} {N : ℕ}, u ^ N ∈ J0 → u ∈ J0 := by
    intro u N hN
    have h2k : ∀ k : ℕ, u ^ (2 ^ k) ∈ J0 → u ∈ J0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        apply ih
        apply hJ0_sq
        rwa [← pow_mul, ← pow_succ]
    refine h2k N ?_
    have hle : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
    rw [← Nat.sub_add_cancel hle, pow_add]
    exact J0.mul_mem_left _ hN
  have haJ_not : aJ ∉ J0 := by
    intro haI
    have h1 := haI 1 1
    rw [iterate_succ, iterate_zero, mul_one, haJ_one] at h1
    have h2 := congrFun h1 1
    have h1_val : (1 : cartanFace d J).val.coeff 0 1 = (1 : K) := by
      change (AddMonoidAlgebra.single (0 : face d J) (1 : G.Point K → K)).coeff 0 1 = 1
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; rfl
    rw [h1_val] at h2
    exact one_ne_zero h2
  have hJ0_G : ∀ g : G.Point K, ∀ {u : cartanFace d J}, u ∈ J0 → faceLeftAct J g u ∈ J0 := by
    intro g u hu n v
    have hit : ∀ k (y : cartanFace d J),
        iterate hst.op k (faceLeftAct J g y) = faceLeftAct J g (iterate hst.op k y) := by
      intro k y
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ, iterate_succ, ih, partialOp_equivariant J p h hr hc s hJ]
    have heq : faceLeftAct J g u * v = faceLeftAct J g (u * faceLeftAct J g⁻¹ v) := by
      rw [map_mul, ← faceLeftAct_mul, mul_inv_cancel, faceLeftAct_one]
    rw [heq, hit]
    funext y
    rw [faceLeftAct_coeff, hu n (faceLeftAct J g⁻¹ v)]
    rfl
  have hzJ_not : zJ ∉ J0 := by
    intro hzI
    obtain ⟨N, hN⟩ := a_J_pow_mem_span_translates J p h hr hc hJ ha_mem
    have hspan_le : Ideal.span (Set.range fun g : G.Point K => faceLeftAct J g zJ) ≤ J0 := by
      rw [Ideal.span_le]
      rintro _ ⟨g, rfl⟩
      exact hJ0_G g hzI
    exact haJ_not (hJ0_pow (hspan_le hN))
  change ¬ ∀ (n : ℕ) (v : cartanFace d J), (iterate hst.op n (zJ * v)).val.coeff 0 = 0 at hzJ_not
  push Not at hzJ_not
  obtain ⟨n, v, hnv⟩ := hzJ_not
  have hkey_n : ∀ k : ℕ, (key δ)^[k] 0 = (2 ^ k - 1) • δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, key]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : δ + ((2 ^ k - 1) • δ + (2 ^ k - 1) • δ) = (1 + (2 ^ k - 1) + (2 ^ k - 1)) • δ := by
        rw [add_nsmul, add_nsmul, one_nsmul, add_assoc]
      rw [h2]
      congr 1
      rw [pow_succ]
      omega
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    apply hnv
    rw [iterate_zero]
    have hδh : 0 < d.height δ.val := by
      by_contra hle
      have h0' : d.height (faceToΛ d J δ).val = 0 :=
        le_antisymm (by rw [faceToΛ_val]; omega) (d.height_nonneg (faceToΛ d J δ))
      exact hδ0 (Subtype.ext (congrArg (Subtype.val : d.Λ → F.P) (p.expansion.height_eq_zero.mp h0')))
    change (zJ.val * v.val).coeff 0 = 0
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
    have hiδ : i = δ := by
      by_contra hne
      have h0' : zJ.val.coeff i = 0 := by
        change (AddMonoidAlgebra.single δ _).coeff i = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
      exact Finsupp.mem_support_iff.mp hi h0'
    subst hiδ
    have hne0 : δ + j ≠ 0 := by
      intro heq
      have hh : d.height (δ.val + j.val) = 0 := by
        have : δ.val + j.val = 0 := congrArg (Subtype.val : face d J → F.P) heq
        rw [this, d.height_zero]
      rw [d.height_add] at hh
      have : 0 ≤ d.height j.val := d.height_nonneg (faceToΛ d J j)
      omega
    exact ite_eq_right hne0
  let μ : face d J := (2 ^ n - 2) • δ
  have hμ_eq : δ + μ = (key δ)^[n] 0 := by
    rw [hkey_n n]
    unfold μ
    calc δ + (2 ^ n - 2) • δ = 1 • δ + (2 ^ n - 2) • δ := by rw [one_nsmul]
      _ = (1 + (2 ^ n - 2)) • δ := (add_nsmul δ 1 (2 ^ n - 2)).symm
      _ = (2 ^ n - 1) • δ := by
        congr 1
        have : 2 ≤ 2 ^ n := Nat.le_self_pow hn_pos.ne' 2
        omega
  let v' : cartanFace d J := (cartanFaceFamily d J).incl μ ((cartanFaceFamily d J).component μ v)
  have hcoeff_v' : (iterate hst.op n (zJ * v')).val.coeff 0 =
      (iterate hst.op n (zJ * v)).val.coeff 0 := by
    change ((cartanFaceFamily d J).component 0 (iterate hst.op n (zJ * v'))).val =
      ((cartanFaceFamily d J).component 0 (iterate hst.op n (zJ * v))).val
    apply congrArg Subtype.val
    apply (partialCell J p h hc hJ).injective 0
    change (partialCell J p h hc hJ).read 0 (iterate hst.op n (zJ * v')) =
      (partialCell J p h hc hJ).read 0 (iterate hst.op n (zJ * v))
    rw [hst.read_iterate, hst.read_iterate]
    congr 1
    change (partialCell J p h hc hJ).res ((key δ)^[n] 0)
        ((cartanFaceFamily d J).component ((key δ)^[n] 0) (zJ * v')) =
      (partialCell J p h hc hJ).res ((key δ)^[n] 0)
        ((cartanFaceFamily d J).component ((key δ)^[n] 0) (zJ * v))
    congr 1
    apply Subtype.ext
    change (zJ.val * v'.val).coeff ((key δ)^[n] 0) = (zJ.val * v.val).coeff ((key δ)^[n] 0)
    have hmul_coeff : ∀ w : cartanFace d J,
        (zJ.val * w.val).coeff ((key δ)^[n] 0) = zJ.val.coeff δ * w.val.coeff μ := by
      intro w
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      by_cases hδs : δ ∈ zJ.val.coeff.support
      · rw [Finset.sum_eq_single_of_mem δ hδs]
        · rw [Finsupp.sum]
          by_cases hμs : μ ∈ w.val.coeff.support
          · rw [Finset.sum_eq_single_of_mem μ hμs, ite_eq_left hμ_eq]
            intro j _ hjne
            exact ite_eq_right fun h => hjne (add_left_cancel (h.trans hμ_eq.symm))
          · rw [Finsupp.notMem_support_iff.mp hμs, mul_zero]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjne : j ≠ μ := fun e => hμs (e ▸ hj)
            exact ite_eq_right fun h => hjne (add_left_cancel (h.trans hμ_eq.symm))
        · intro i hi hine
          exfalso
          apply Finsupp.mem_support_iff.mp hi
          change (AddMonoidAlgebra.single δ _).coeff i = 0
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hine]
      · rw [Finsupp.notMem_support_iff.mp hδs, zero_mul]
        refine Finset.sum_eq_zero fun i hi => ?_
        exfalso
        by_cases hiδ : i = δ
        · exact hδs (hiδ ▸ hi)
        · apply Finsupp.mem_support_iff.mp hi
          change (AddMonoidAlgebra.single δ _).coeff i = 0
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hiδ]
    rw [hmul_coeff v', hmul_coeff v]
    have : v'.val.coeff μ = v.val.coeff μ := by
      change (AddMonoidAlgebra.single μ (v.val.coeff μ)).coeff μ = v.val.coeff μ
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [this]
  have hpure0 : (partialCell J p h hc hJ).Pure 0 (iterate hst.op n (zJ * v'))
      (iterate (cartier K ↥(outRoots d J)) n (1 * (partialCell J p h hc hJ).read μ v)) := by
    have hm := hzJ_pure.mul ((partialCell J p h hc hJ).incl μ ((cartanFaceFamily d J).component μ v))
    rw [hμ_eq] at hm
    exact hst.iterate_pure hm
  obtain ⟨u0, hu0_eq, _⟩ := hpure0
  have hu0_ne : u0.val ≠ 0 := by
    intro h0
    apply hnv
    rw [← hcoeff_v', hu0_eq]
    change (AddMonoidAlgebra.single (0 : face d J) u0.val).coeff 0 = 0
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, h0]
  obtain ⟨a0, ha0⟩ := u0.property.1
  have ha0' : G.regular a0 = u0.val := ha0
  have ha0_mem : a0 ∈ d.inducedSpace 0 := by rw [d.mem_inducedSpace, ha0']; exact u0.property
  let c : K := G.regular a0 1
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hu0_ne
    have ha0_eq0 : a0 = 0 := by
      have h1 : a0 + 1 ∈ d.inducedSpace 0 := (d.inducedSpace 0).add_mem ha0_mem inducedSpace_one
      have hval : G.regular (a0 + 1) 1 = 1 := by
        rw [map_add, Pi.add_apply, map_one, show G.regular a0 1 = c from rfl, hc0, zero_add]; rfl
      have := p.sectionData.normalized_zero h1 hval
      exact add_right_cancel (this.trans (zero_add (1 : A)).symm)
    rw [← ha0', ha0_eq0, map_zero]
  have hu0_scalar : u0 = c • ⟨1, d.nabla_one⟩ := by
    apply Subtype.ext
    rw [← ha0']
    have ha0_eq : a0 = c • (1 : A) := by
      have h1 : c⁻¹ • a0 ∈ d.inducedSpace 0 := Submodule.smul_mem _ _ ha0_mem
      have hval : G.regular (c⁻¹ • a0) 1 = 1 := by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hc_ne
      have h2 := p.sectionData.normalized_zero h1 hval
      have h3 := congrArg (c • ·) h2
      rwa [smul_smul, mul_inv_cancel₀ hc_ne, one_smul] at h3
    rw [ha0_eq, map_smul, map_one]
    rfl
  have hiter_eq : iterate hst.op n (zJ * v') = algebraMap K (cartanFace d J) c := by
    rw [hu0_eq, hu0_scalar, map_smul, (cartanFaceFamily d J).incl_unit,
      Algebra.algebraMap_eq_smul_one]
  refine ⟨n, (algebraMap K (cartanFace d J) c⁻¹) ^ (2 ^ n) * v', ?_⟩
  have hfl_n : FLinear n (iterate hst.op n) := hst.linear.iter n
  rw [mul_left_comm zJ, hfl_n, hiter_eq, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]

/-- Exhaustive Cartier operator on `cartanFace d J` with exact height shift `h(δ_J)` and
exact degree shift `d(δ_J)` for EVERY opposition-stable `J`. -/
theorem cartanFace_exhaustive (red : G.Reductive) (hJ : OppositionStable d J) :
    ∃ f : cartanFace d J →+ cartanFace d J,
      Exhaustive f ∧
      Shift (faceHeightPart d J) (d.height (deltaFace d J)).toNat f ∧
      Shift (faceDegreePart d J) (d.degree (deltaFace d J)).toNat f := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  let : CharP (cartanFace d J) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (cartanFace d J)) 2 (by decide)
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have h : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  let hc := rank.central
  have hst := partialCell_stable J p h hr hc red.smooth hJ
  have hfu := partialCell_full J p h hr hc red.smooth hJ
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩
  let zJ : cartanFace d J :=
    (cartanFaceFamily d J).incl δ ⟨G.regular (p.topSection (faceToΛ d J δ)), topSection_mem_face J p δ⟩
  have hzJ_pure : (partialCell J p h hc hJ).Pure δ zJ 1 := by
    refine ⟨_, rfl, ?_⟩
    rw [partialCell_res J p h hc hJ (i := δ) (topSection_mem_face J p δ)]
    apply Polar.polynomial_ext; intro z
    rw [partialChart_at, map_one]
    exact p.topSection_at_upper _ (partialWord_mem_upper p.parameters h J z)
  obtain ⟨a, ha_mem, _, ha_cart⟩ := exists_face_trace_one J p h hr hc red.smooth hJ
  let aJ : cartanFace d J := (cartanFaceFamily d J).incl δ ⟨G.regular a, ha_mem⟩
  have haJ_pure : (partialCell J p h hc hJ).Pure δ aJ (partialChart p.parameters J a) :=
    ⟨_, rfl, partialCell_res J p h hc hJ (i := δ) ha_mem⟩
  have haJ_one : hst.op aJ = 1 := by
    have he : (partialCell J p h hc hJ).Pure (key δ 0) aJ (partialChart p.parameters J a) := by
      simpa only [key, add_zero] using haJ_pure
    have hm := hst.on_pure he
    rw [ha_cart] at hm
    exact hm.unique (partialCell J p h hc hJ).unit
  have hreaches_zJ : Reaches hst.op zJ := reaches_face_top J p h hr hc red.smooth hJ
  have hexh : Exhaustive hst.op := by
    refine ⟨hst.linear, fun x hx => ?_, aJ, haJ_one⟩
    obtain ⟨m, n, y, he⟩ := hst.power_of_highest hfu hzJ_pure hx
    exact (hreaches_zJ.pow hst.linear m).pull hst.linear he
  have hht_nonneg : 0 ≤ d.height (deltaFace d J) := d.height_nonneg (faceToΛ d J δ)
  have hdeg_nonneg : 0 ≤ d.degree (deltaFace d J) := d.degree_nonneg (faceToΛ d J δ)
  refine ⟨hst.op, hexh, ?_, ?_⟩
  · exact hst.shift (u := fun i : face d J => d.height i.val)
      (fun i j => d.height_add i.val j.val) (Int.toNat_of_nonneg hht_nonneg).symm
  · exact hst.shift (u := fun i : face d J => d.degree i.val)
      (fun i j => d.degree_add i.val j.val) (Int.toNat_of_nonneg hdeg_nonneg).symm

end FixedFace

end PartialCell

/-! ### Part 4: Krull dimension `ringKrullDim (cartanFace d J) = D_J d J` -/

section FaceDimension

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

/-- Localizing an integral domain at a single nonzero element `s` preserves the Krull dimension
of the local ring at any maximal ideal not containing `s`. -/
private theorem local_dim_of_away {R L : Type} [CommRing R] [CommRing L] [IsDomain R] [IsDomain L]
    (f : R →+* L) (hf : Function.Injective f) (s : R) (hs_unit : IsUnit (f s))
    (hsurj : ∀ y : L, ∃ (x : R) (k : ℕ), y * (f s) ^ k = f x)
    (M_L : Ideal L) [M_L.IsMaximal] (M_R : Ideal R) (hMR : M_R = M_L.comap f) [M_R.IsMaximal] :
    ringKrullDim (Localization.AtPrime M_R) = ringKrullDim (Localization.AtPrime M_L) := by
  let g : R →+* Localization.AtPrime M_L := (algebraMap L (Localization.AtPrime M_L)).comp f
  let : Algebra R (Localization.AtPrime M_L) := g.toAlgebra
  have hM_L_prime : M_L.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hM_R_prime : M_R.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have hs_not : f s ∉ M_L := fun hm =>
    (Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem M_L hm hs_unit)
  have hs_not_R : s ∉ M_R := by rw [hMR]; exact hs_not
  have hloc : IsLocalization M_R.primeCompl (Localization.AtPrime M_L) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      have huL : f u ∈ M_L.primeCompl := fun hm => hu (by rw [hMR]; exact hm)
      exact IsLocalization.map_units (Localization.AtPrime M_L) ⟨f u, huL⟩
    · intro z
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj M_L.primeCompl z
      obtain ⟨a', k, ha'⟩ := hsurj a
      obtain ⟨b', l, hb'⟩ := hsurj b
      have hb'_not : b' ∉ M_R := by
        rw [hMR]
        intro hmem
        have h1 : b * (f s) ^ l ∈ M_L := by rwa [hb']
        rcases hM_L_prime.mem_or_mem h1 with hb_mem | hsl_mem
        · exact hb hb_mem
        · exact hs_not (hM_L_prime.mem_of_pow_mem l hsl_mem)
      let m := max k l
      have hkm : k ≤ m := le_max_left k l
      have hlm : l ≤ m := le_max_right k l
      let x := a' * s ^ (m - k)
      let y := b' * s ^ (m - l)
      have hy_mem : y ∈ M_R.primeCompl :=
        M_R.primeCompl.mul_mem hb'_not (M_R.primeCompl.pow_mem hs_not_R (m - l))
      refine ⟨⟨x, ⟨y, hy_mem⟩⟩, ?_⟩
      change z * algebraMap L (Localization.AtPrime M_L) (f y) =
        algebraMap L (Localization.AtPrime M_L) (f x)
      have hfx : f x = a * (f s) ^ m := by
        change f (a' * s ^ (m - k)) = _
        rw [map_mul, map_pow, ← ha', mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]
      have hfy : f y = b * (f s) ^ m := by
        change f (b' * s ^ (m - l)) = _
        rw [map_mul, map_pow, ← hb', mul_assoc, ← pow_add, Nat.add_sub_of_le hlm]
      rw [hfx, hfy, map_mul, map_mul, ← mul_assoc, hab]
    · intro x y hxy
      have h_injL : Function.Injective (algebraMap L (Localization.AtPrime M_L)) :=
        IsLocalization.injective (Localization.AtPrime M_L)
          (fun a ha => mem_nonZeroDivisors_of_ne_zero fun ha0 =>
            (Ideal.mem_primeCompl_iff.mp ha) (ha0 ▸ M_L.zero_mem))
      have heq : x = y := hf (h_injL hxy)
      exact ⟨1, by rw [heq]⟩
  let e := IsLocalization.algEquiv M_R.primeCompl (Localization.AtPrime M_R) (Localization.AtPrime M_L)
  exact ringKrullDim_eq_of_ringEquiv e.toRingEquiv

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Free `ℤ`-linear equivalence `faceLattice d J ≃ₗ[ℤ] (Fin (r_J d J) → ℤ)`. -/
theorem faceLattice_equiv_fin (hs : d.RootSupport) (hex : d.Expansion)
    (w : d.Representative) (hJ : OppositionStable d J) :
    Nonempty (faceLattice d J ≃ₗ[ℤ] (Fin (r_J d J) → ℤ)) := by
  let b := Module.Free.chooseBasis ℤ (faceLattice d J)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (faceLattice d J)) = r_J d J := by
    rw [← Module.finrank_eq_card_chooseBasisIndex]
    exact finrank_faceLattice hs hex w hJ
  let σ := Fintype.equivFinOfCardEq hcard
  let e1 : faceLattice d J ≃ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ (faceLattice d J) →₀ ℤ) := b.repr
  let e2 : (Module.Free.ChooseBasisIndex ℤ (faceLattice d J) →₀ ℤ) ≃ₗ[ℤ]
      (Module.Free.ChooseBasisIndex ℤ (faceLattice d J) → ℤ) :=
    Finsupp.linearEquivFunOnFinite ℤ ℤ _
  let e3 : (Module.Free.ChooseBasisIndex ℤ (faceLattice d J) → ℤ) ≃ₗ[ℤ] (Fin (r_J d J) → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ σ.symm
  exact ⟨(e1.trans e2).trans e3⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Every element of `faceLattice d J` can be shifted into `face d J` by a nonnegative multiple
of `deltaFace d J`. -/
theorem faceLattice_shift_into_face (hs : d.RootSupport) (hno : d.NoDouble) (o : d.Opposes)
    (hJ : OppositionStable d J) {w : F.P} (hw : w ∈ faceLattice d J) :
    ∃ m : ℕ, w + m • deltaFace d J ∈ face d J := by
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  have hδ := (deltaFace_mem_face hs hno o hJ).1
  let m : ℕ := (outRoots d J).sup (fun β => (-Lattice.pair w (d.coroot β)).toNat)
  refine ⟨m, mem_face_iff_faceLattice_dominant.mpr ⟨?_, ?_⟩⟩
  · exact (faceLattice d J).add_mem hw
      ((faceLattice d J).smul_mem (m : ℤ) (face_subset_faceLattice d J hδ))
  · intro β hβ
    rw [add_pair, show m • deltaFace d J = (m : ℤ) • deltaFace d J from rfl, smul_pair]
    by_cases hβS : β ∈ subsystem d J
    · rw [pair_eq_zero_of_mem_subsystem hJroot hw.2 hβS,
        pair_eq_zero_of_mem_subsystem hJroot hδ.2 hβS, mul_zero, add_zero]
    · have hβout : β ∈ outRoots d J := Finset.mem_sdiff.mpr ⟨hβ, hβS⟩
      have hpos : 0 < Lattice.pair (deltaFace d J) (d.coroot β) :=
        deltaFace_pair_pos hs hno o hJ hβout
      have hle : (-Lattice.pair w (d.coroot β)).toNat ≤ m :=
        Finset.le_sup (f := fun b => (-Lattice.pair w (d.coroot b)).toNat) hβout
      have h1 : -Lattice.pair w (d.coroot β) ≤ (m : ℤ) := by omega
      have h2 : (m : ℤ) ≤ (m : ℤ) * Lattice.pair (deltaFace d J) (d.coroot β) := by
        nlinarith
      omega

/-- Exact Krull dimension of the face Cartan algebra: `ringKrullDim (cartanFace d J) = D_J d J`
for EVERY opposition-stable `J` (including `J = ∅` and `J = simpleRoots d.roots`). -/
theorem cartanFace_dim (red : G.Reductive) (hJ : OppositionStable d J) :
    ringKrullDim (cartanFace d J) = ↑(D_J d J) := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have h : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  let hc := rank.central
  have hinv : d.InvolutiveLongest := (h.longestRepresentative hc).involutive
  have hfu := partialCell_full J p h hr hc red.smooth hJ
  obtain ⟨e_lat⟩ := faceLattice_equiv_fin d J h.support p.expansion (h.longestRepresentative hc) hJ
  -- Target Laurent ring L0 := (Poly (outRoots d J) K)[Fin (r_J d J) → ℤ]
  let P_out := Poly ↥(outRoots d J) K
  let Lat := Fin (r_J d J) → ℤ
  let L0 := AddMonoidAlgebra P_out Lat
  let I := ↥(outRoots d J) ⊕ Fin (r_J d J)
  let P_all := Poly I K
  -- Map 1: φ0 : Poly (outRoots ⊕ Fin r_J) K →ₐ[K] L0
  let tUnit (v : Lat) : L0 := AddMonoidAlgebra.single v (1 : P_out)
  have htUnit_mul : ∀ v w : Lat, tUnit v * tUnit w = tUnit (v + w) := fun v w =>
    (AddMonoidAlgebra.single_mul_single (m₁ := v) (m₂ := w) (r₁ := (1 : P_out)) (r₂ := 1)).trans
      (by rw [one_mul])
  have htUnit_zero : tUnit 0 = 1 := rfl
  let φ0 : P_all →ₐ[K] L0 :=
    MvPolynomial.aeval (Sum.elim
      (fun α : outRoots d J => AddMonoidAlgebra.single (0 : Lat) (MvPolynomial.X α : P_out))
      (fun j : Fin (r_J d J) => tUnit (Pi.single j (1 : ℤ))))
  have hφ0_rename : ∀ q : P_out, φ0 (MvPolynomial.rename Sum.inl q) = AddMonoidAlgebra.single (0 : Lat) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      change algebraMap K L0 c = AddMonoidAlgebra.single (0 : Lat) (MvPolynomial.C c)
      rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
        Algebra.smul_def, mul_one]; rfl
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, ← AddMonoidAlgebra.single_add]
    | mul_X p₁ α ih =>
      rw [map_mul, map_mul, ih, MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inl,
        AddMonoidAlgebra.single_mul_single, add_zero]
  have hφ0_prod : ∀ e : Fin (r_J d J) → ℕ,
      φ0 (∏ j : Fin (r_J d J), (MvPolynomial.X (Sum.inr j) : P_all) ^ e j) =
        tUnit (fun j => (e j : ℤ)) := by
    intro e
    rw [map_prod]
    have hpow : ∀ j : Fin (r_J d J),
        φ0 ((MvPolynomial.X (Sum.inr j) : P_all) ^ e j) = tUnit (Pi.single j (e j : ℤ)) := by
      intro j
      rw [map_pow, MvPolynomial.aeval_X, Sum.elim_inr]
      induction e j with
      | zero => rw [pow_zero, Nat.cast_zero, Pi.single_zero]; rfl
      | succ n ih =>
        rw [pow_succ, ih, htUnit_mul, Nat.cast_succ]
        congr 1; funext k
        rw [Pi.add_apply]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
    simp_rw [hpow]
    have hfin : ∀ S : Finset (Fin (r_J d J)),
        ∏ j ∈ S, tUnit (Pi.single j (e j : ℤ)) = tUnit (∑ j ∈ S, Pi.single j (e j : ℤ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [htUnit_zero]
      | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, htUnit_mul]
    rw [hfin Finset.univ]
    congr 1; funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · exact Pi.single_eq_same (M := fun _ : Fin (r_J d J) => ℤ) j (e j : ℤ)
    · intro k _ hkj; exact Pi.single_eq_of_ne (M := fun _ : Fin (r_J d J) => ℤ) (Ne.symm hkj) (e k : ℤ)
  have hsmul_single0 : ∀ (q : P_out) (y : L0), q • y = AddMonoidAlgebra.single (0 : Lat) q * y := by
    intro q y
    induction y using AddMonoidAlgebra.induction_on with
    | of v =>
      change q • AddMonoidAlgebra.single v (1 : P_out) =
        AddMonoidAlgebra.single (0 : Lat) q * AddMonoidAlgebra.single v (1 : P_out)
      rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.single_mul_single, smul_eq_mul,
        mul_one, zero_add]
    | add y₁ y₂ ih₁ ih₂ => rw [smul_add, mul_add, ih₁, ih₂]
    | smul r y₁ ih => rw [smul_comm, ih, mul_smul_comm]
  let T_prod : P_all := ∏ j : Fin (r_J d J), (MvPolynomial.X (Sum.inr j) : P_all)
  have hT_prod_eq : φ0 T_prod = tUnit (fun _ => 1) := by
    simpa [T_prod] using hφ0_prod (fun _ => 1)
  have hT_unit : IsUnit (φ0 T_prod) := by
    rw [hT_prod_eq]
    refine isUnit_iff_exists_inv.mpr ⟨tUnit (fun _ => -1), ?_⟩
    rw [htUnit_mul]
    have : (fun _ : Fin (r_J d J) => (1 : ℤ)) + (fun _ => -1) = 0 := by funext j; simp
    rw [this, htUnit_zero]
  have hφ0_surj : ∀ y : L0, ∃ (x : P_all) (k : ℕ), y * (φ0 T_prod) ^ k = φ0 x := by
    intro y
    induction y using AddMonoidAlgebra.induction_on with
    | of v =>
      let k : ℕ := Finset.univ.sup (fun j : Fin (r_J d J) => (-v j).toNat)
      have hnonneg : ∀ j, 0 ≤ v j + (k : ℤ) := fun j => by
        have hle : (-v j).toNat ≤ k :=
          Finset.le_sup (f := fun j : Fin (r_J d J) => (-v j).toNat) (Finset.mem_univ j)
        omega
      let e : Fin (r_J d J) → ℕ := fun j => (v j + (k : ℤ)).toNat
      refine ⟨∏ j : Fin (r_J d J), (MvPolynomial.X (Sum.inr j) : P_all) ^ e j, k, ?_⟩
      rw [hT_prod_eq, hφ0_prod]
      have hpow_k : (tUnit (fun _ => 1)) ^ k = tUnit (fun _ => (k : ℤ)) := by
        induction k with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, ih, htUnit_mul]
          congr 1
      rw [hpow_k]
      change tUnit v * tUnit (fun _ => (k : ℤ)) = tUnit (fun j => (e j : ℤ))
      rw [htUnit_mul]
      congr 1; funext j
      exact (Int.toNat_of_nonneg (hnonneg j)).symm
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨x₁, k₁, h₁⟩ := ih₁
      obtain ⟨x₂, k₂, h₂⟩ := ih₂
      refine ⟨x₁ * T_prod ^ k₂ + x₂ * T_prod ^ k₁, k₁ + k₂, ?_⟩
      rw [add_mul, map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
        ← mul_assoc, h₁, mul_comm (φ0 T_prod ^ k₁), ← mul_assoc, h₂]
    | smul q y₁ ih =>
      obtain ⟨x₁, k₁, h₁⟩ := ih
      refine ⟨MvPolynomial.rename Sum.inl q * x₁, k₁, ?_⟩
      rw [map_mul, hφ0_rename, ← h₁, hsmul_single0, mul_assoc]
  have hφ0_inj : Function.Injective φ0 := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply MvPolynomial.ext
    intro m
    let v : Lat := fun j => (m (Sum.inr j) : ℤ)
    let m_out : ↥(outRoots d J) →₀ ℕ := m.comapDomain Sum.inl Sum.inl_injective.injOn
    have hcoeff : ∀ p : P_all, ((φ0 p).coeff v).coeff m_out = p.coeff m := by
      intro p
      induction p using MvPolynomial.induction_on' with
      | monomial a c =>
        have hsplit : MvPolynomial.monomial a c =
            MvPolynomial.rename Sum.inl (MvPolynomial.monomial (a.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
              ∏ j : Fin (r_J d J), (MvPolynomial.X (Sum.inr j) : P_all) ^ a (Sum.inr j) := by
          rw [MvPolynomial.rename_monomial, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
            mul_assoc]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fintype.prod_sum_type, Fintype.prod_sum_type]
          have h1 : ∏ j : Fin (r_J d J), (MvPolynomial.X (Sum.inr j) : P_all) ^
              (Finsupp.mapDomain Sum.inl (a.comapDomain Sum.inl Sum.inl_injective.injOn)) (Sum.inr j) = 1 := by
            refine Finset.prod_eq_one fun j _ => ?_
            have hnot : (Sum.inr j : I) ∉ Set.range (Sum.inl : ↥(outRoots d J) → I) := by
              rintro ⟨α, hα⟩; cases hα
            rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, pow_zero]
          rw [h1, mul_one]
          congr 1
          refine Finset.prod_congr rfl fun α _ => ?_
          rw [mapDomain_inj_apply Sum.inl_injective, Finsupp.comapDomain_apply]
        have hmul_s : AddMonoidAlgebra.single (0 : Lat)
              (MvPolynomial.monomial (a.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
              tUnit (fun j => (a (Sum.inr j) : ℤ)) =
            AddMonoidAlgebra.single (fun j => (a (Sum.inr j) : ℤ))
              (MvPolynomial.monomial (a.comapDomain Sum.inl Sum.inl_injective.injOn) c) := by
          dsimp only [tUnit]
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hsplit, map_mul, hφ0_rename, hφ0_prod, hmul_s,
          AddMonoidAlgebra.coeff_single, ← hsplit, MvPolynomial.coeff_monomial]
        by_cases hveq : v = fun j => (a (Sum.inr j) : ℤ)
        · rw [hveq, Finsupp.single_eq_same, MvPolynomial.coeff_monomial]
          by_cases hm_eq : a.comapDomain Sum.inl Sum.inl_injective.injOn = m_out
          · have ham : a = m := by
              ext (α | j)
              · exact congrArg (fun g : ↥(outRoots d J) →₀ ℕ => g α) hm_eq
              · exact Nat.cast_injective (congrFun hveq j).symm
            rw [ite_eq_left hm_eq, ite_eq_left ham]
          · have ham : a ≠ m := fun h => hm_eq (by subst h; rfl)
            rw [ite_eq_right hm_eq, ite_eq_right ham]
        · have ham : a ≠ m := fun h => hveq (by subst h; rfl)
          rw [Finsupp.single_eq_of_ne hveq, ite_eq_right ham]
          rfl
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂]
    have h0 := hcoeff f
    rw [hf, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    change (0 : P_out).coeff m_out = f.coeff m at h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact h0.symm
  -- Deduce IsDomain L0 via IsLocalization.Away T_prod L0
  have hT_ne : T_prod ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => MvPolynomial.X_ne_zero (Sum.inr j)
  have hL0_dom : IsDomain L0 := by
    let : Algebra P_all L0 := φ0.toRingHom.toAlgebra
    have hloc_T : IsLocalization (Submonoid.powers T_prod) L0 := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨_, ⟨k, rfl⟩⟩
        change IsUnit (φ0 (T_prod ^ k))
        rw [map_pow]; exact hT_unit.pow k
      · intro y
        obtain ⟨x, k, hxk⟩ := hφ0_surj y
        exact ⟨⟨x, ⟨T_prod ^ k, ⟨k, rfl⟩⟩⟩, by
          change y * φ0 (T_prod ^ k) = φ0 x
          rw [map_pow]; exact hxk⟩
      · intro x y hxy
        exact ⟨1, by rw [hφ0_inj hxy]⟩
    have : IsLocalization (Submonoid.powers T_prod) L0 := hloc_T
    exact IsLocalization.isDomain_of_le_nonZeroDivisors L0 (M := Submonoid.powers T_prod) (by
      rintro _ ⟨k, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hT_ne))
  -- Map 2: ψ0 : cartanFace d J →ₐ[K] L0 sending incl i u ↦ single (e_lat i) (partialCell.res i u)
  let e_face (i : face d J) : Lat := e_lat ⟨i.val, face_subset_faceLattice d J i.property⟩
  have he_face_inj : Function.Injective e_face := fun i j hij =>
    Subtype.ext (congrArg (Subtype.val : faceLattice d J → F.P) (e_lat.injective hij))
  have he_face_zero : e_face 0 = 0 := map_zero e_lat
  have he_face_add : ∀ i j : face d J, e_face (i + j) = e_face i + e_face j :=
    fun i j => map_add e_lat ⟨i.val, face_subset_faceLattice d J i.property⟩
      ⟨j.val, face_subset_faceLattice d J j.property⟩
  let cell := partialCell J p h hc hJ
  let ψ0_lin : cartanFace d J →ₗ[K] L0 :=
    { toFun := fun x => ∑ i ∈ x.val.coeff.support,
        AddMonoidAlgebra.single (e_face i) (cell.res i ((cartanFaceFamily d J).component i x))
      map_add' := fun x y => by
        let S := x.val.coeff.support ∪ y.val.coeff.support
        have hxS : x.val.coeff.support ⊆ S := Finset.subset_union_left
        have hyS : y.val.coeff.support ⊆ S := Finset.subset_union_right
        have hxyS : (x + y).val.coeff.support ⊆ S := by
          intro i hi
          have hmem : (x.val + y.val).coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hmem
          by_cases hx0 : x.val.coeff i = 0
          · rw [hx0, zero_add] at hmem
            exact hyS (Finsupp.mem_support_iff.mpr hmem)
          · exact hxS (Finsupp.mem_support_iff.mpr hx0)
        have hzero : ∀ (z : cartanFace d J) (i : face d J), i ∉ z.val.coeff.support →
            AddMonoidAlgebra.single (e_face i) (cell.res i ((cartanFaceFamily d J).component i z)) = 0 := by
          intro z i hi
          have hc0 : (cartanFaceFamily d J).component i z = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hi)
          rw [hc0, map_zero, AddMonoidAlgebra.single_zero]
        rw [Finset.sum_subset hxyS (fun i _ hi => hzero (x + y) i hi),
          Finset.sum_subset hxS (fun i _ hi => hzero x i hi),
          Finset.sum_subset hyS (fun i _ hi => hzero y i hi),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, map_add, AddMonoidAlgebra.single_add]
      map_smul' := fun c x => by
        dsimp only [RingHom.id_apply]
        have hsub : (c • x).val.coeff.support ⊆ x.val.coeff.support := by
          intro i hi
          have hmem : (c • x.val).coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hmem
          exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_smul hmem)
        rw [Finset.sum_subset hsub (fun i _ hi => by
          have hc0 : (cartanFaceFamily d J).component i (c • x) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hi)
          rw [hc0, map_zero, AddMonoidAlgebra.single_zero]), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, AddMonoidAlgebra.smul_single] }
  have hψ0_incl : ∀ (i : face d J) (u : (cartanFaceFamily d J).space i),
      ψ0_lin ((cartanFaceFamily d J).incl i u) = AddMonoidAlgebra.single (e_face i) (cell.res i u) := by
    intro i u
    by_cases hu : u.val = 0
    · have h0 : u = 0 := Subtype.ext hu
      rw [h0, map_zero, map_zero, map_zero, AddMonoidAlgebra.single_zero]
    · have hsupp : ((cartanFaceFamily d J).incl i u).val.coeff.support = {i} := by
        ext j
        rw [Finset.mem_singleton, Finsupp.mem_support_iff]
        change (AddMonoidAlgebra.single i u.val).coeff j ≠ 0 ↔ j = i
        rw [AddMonoidAlgebra.coeff_single]
        by_cases hji : j = i
        · rw [hji, Finsupp.single_eq_same]; exact ⟨fun _ => rfl, fun _ => hu⟩
        · rw [Finsupp.single_eq_of_ne hji]; exact ⟨fun h => (h rfl).elim, fun h => (hji h).elim⟩
      change ∑ j ∈ ((cartanFaceFamily d J).incl i u).val.coeff.support, _ = _
      rw [hsupp, Finset.sum_singleton, IndexedAlgebra.component_incl]
  let ψ0 : cartanFace d J →ₐ[K] L0 :=
    { toFun := ψ0_lin
      map_zero' := map_zero ψ0_lin
      map_add' := map_add ψ0_lin
      map_one' := by
        rw [← (cartanFaceFamily d J).incl_unit, hψ0_incl, he_face_zero, cell.one]; rfl
      map_mul' := fun x y => by
        induction x using (cartanFaceFamily d J).induction with
        | zero => rw [zero_mul, map_zero, zero_mul]
        | add x₁ x₂ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]
        | hom i u =>
          induction y using (cartanFaceFamily d J).induction with
          | zero => rw [mul_zero, map_zero, mul_zero]
          | add y₁ y₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
          | hom j v =>
            rw [(cartanFaceFamily d J).incl_mul, hψ0_incl, hψ0_incl, hψ0_incl,
              AddMonoidAlgebra.single_mul_single, he_face_add, cell.product]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, ← (cartanFaceFamily d J).incl_unit,
          hψ0_incl, he_face_zero, cell.one, Algebra.algebraMap_eq_smul_one]; rfl }
  have hψ0_coeff : ∀ (x : cartanFace d J) (i : face d J),
      (ψ0 x).coeff (e_face i) = cell.res i ((cartanFaceFamily d J).component i x) := by
    intro x i
    change (∑ j ∈ x.val.coeff.support,
      AddMonoidAlgebra.single (e_face j) (cell.res j ((cartanFaceFamily d J).component j x))).coeff (e_face i) = _
    have hsum_eval : ∀ (S : Finset (face d J)) (f : face d J → Lat →₀ P_out) (v : Lat),
        (∑ j ∈ S, f j) v = ∑ j ∈ S, f j v := fun S f v => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [AddMonoidAlgebra.coeff_sum, hsum_eval]
    by_cases hi : i ∈ x.val.coeff.support
    · rw [Finset.sum_eq_single_of_mem i hi]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro j _ hji
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hji (he_face_inj h).symm)]
    · have hc0 : (cartanFaceFamily d J).component i x = 0 :=
        Subtype.ext (Finsupp.notMem_support_iff.mp hi)
      rw [hc0, map_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hji (he_face_inj h).symm)]
  have hψ0_inj : Function.Injective ψ0 := by
    intro x y hxy
    apply Indexed.ext; intro i
    have hc := congrArg (fun w : L0 => w.coeff (e_face i)) hxy
    rw [hψ0_coeff, hψ0_coeff] at hc
    exact congrArg Subtype.val (cell.injective i hc)
  -- Localizing at zJ gives L0!
  let δ : face d J := ⟨deltaFace d J, (deltaFace_mem_face h.support hr p.opposes hJ).1⟩
  let zJ : cartanFace d J :=
    (cartanFaceFamily d J).incl δ ⟨G.regular (p.topSection (faceToΛ d J δ)), topSection_mem_face J p δ⟩
  have hψ0_zJ : ψ0 zJ = tUnit (e_face δ) := by
    change ψ0_lin ((cartanFaceFamily d J).incl δ _) = _
    rw [hψ0_incl]
    congr 1
    rw [partialCell_res J p h hc hJ (i := δ) (topSection_mem_face J p δ)]
    apply Polar.polynomial_ext; intro z
    rw [partialChart_at, map_one]
    exact p.topSection_at_upper _ (partialWord_mem_upper p.parameters h J z)
  have hzJ_unit : IsUnit (ψ0 zJ) := by
    rw [hψ0_zJ]
    exact isUnit_iff_exists_inv.mpr ⟨tUnit (-e_face δ), by rw [htUnit_mul, add_neg_cancel, htUnit_zero]⟩
  have hψ0_surj : ∀ y : L0, ∃ (x : cartanFace d J) (k : ℕ), y * (ψ0 zJ) ^ k = ψ0 x := by
    intro y
    have hsingle : ∀ (v : Lat) (q : P_out), ∃ (x : cartanFace d J) (k : ℕ),
        AddMonoidAlgebra.single v q * (ψ0 zJ) ^ k = ψ0 x := by
      intro v q
      obtain ⟨i, x₁, hx₁⟩ := hfu.2 q
      let w : F.P := (e_lat.symm v).val - i.val
      have hw : w ∈ faceLattice d J :=
        (faceLattice d J).sub_mem (e_lat.symm v).property (face_subset_faceLattice d J i.property)
      obtain ⟨k, hk⟩ := faceLattice_shift_into_face d J h.support hr p.opposes hJ hw
      let j : face d J := ⟨w + k • deltaFace d J, hk⟩
      obtain ⟨y₁, hy₁⟩ := hfu.1 j
      refine ⟨x₁ * y₁, k, ?_⟩
      obtain ⟨u₁, rfl, hu₁⟩ := hx₁
      obtain ⟨u₂, rfl, hu₂⟩ := hy₁
      rw [map_mul, show ψ0 ((cartanFaceFamily d J).incl i u₁) = AddMonoidAlgebra.single (e_face i) q by
        change ψ0_lin _ = _; rw [hψ0_incl, hu₁],
        show ψ0 ((cartanFaceFamily d J).incl j u₂) = AddMonoidAlgebra.single (e_face j) 1 by
        change ψ0_lin _ = _; rw [hψ0_incl, hu₂],
        AddMonoidAlgebra.single_mul_single, mul_one, hψ0_zJ]
      have hpow_k : ∀ n : ℕ, (tUnit (e_face δ)) ^ n = tUnit (n • e_face δ) := fun n => by
        induction n with
        | zero => simp [htUnit_zero]
        | succ n ih => rw [pow_succ, ih, htUnit_mul, succ_nsmul]
      rw [hpow_k k, show AddMonoidAlgebra.single v q * tUnit (k • e_face δ) =
        AddMonoidAlgebra.single (v + k • e_face δ) q by
        dsimp only [tUnit]; rw [AddMonoidAlgebra.single_mul_single, mul_one]]
      congr 1
      have hv_eq : v = e_lat (e_lat.symm v) := (e_lat.apply_symm_apply v).symm
      have hij : (⟨i.val, face_subset_faceLattice d J i.property⟩ : faceLattice d J) +
          ⟨j.val, face_subset_faceLattice d J j.property⟩ =
          e_lat.symm v + k • ⟨δ.val, face_subset_faceLattice d J δ.property⟩ := by
        apply Subtype.ext
        change i.val + ((e_lat.symm v).val - i.val + k • deltaFace d J) =
          (e_lat.symm v).val + k • deltaFace d J
        abel
      calc v + k • e_face δ
          = e_lat (e_lat.symm v) + k • e_lat ⟨δ.val, face_subset_faceLattice d J δ.property⟩ := by
              rw [← hv_eq]
        _ = e_lat (e_lat.symm v + k • ⟨δ.val, face_subset_faceLattice d J δ.property⟩) := by
              rw [map_add, map_nsmul]
        _ = e_lat (⟨i.val, face_subset_faceLattice d J i.property⟩ +
              ⟨j.val, face_subset_faceLattice d J j.property⟩) := by rw [← hij]
        _ = e_face i + e_face j := map_add e_lat _ _
    induction y using AddMonoidAlgebra.induction_on with
    | of v => exact hsingle v 1
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨x₁, k₁, h₁⟩ := ih₁
      obtain ⟨x₂, k₂, h₂⟩ := ih₂
      refine ⟨x₁ * zJ ^ k₂ + x₂ * zJ ^ k₁, k₁ + k₂, ?_⟩
      rw [add_mul, map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
        ← mul_assoc, h₁, mul_comm (ψ0 zJ ^ k₁), ← mul_assoc, h₂]
    | smul q y₁ ih =>
      obtain ⟨x₁, k₁, h₁⟩ := ih
      obtain ⟨x₂, k₂, h₂⟩ := hsingle 0 q
      refine ⟨x₂ * x₁, k₂ + k₁, ?_⟩
      rw [hsmul_single0, map_mul, pow_add, ← mul_assoc, mul_right_comm (AddMonoidAlgebra.single 0 q),
        h₂, mul_assoc, h₁]
  -- Closed point ev : L0 →ₐ[K] K sending X_α ↦ 0 and T_j ↦ 1!
  let ev_poly : P_out →ₐ[K] K := MvPolynomial.aeval (0 : ↥(outRoots d J) → K)
  let ev : L0 →ₐ[K] K :=
    AddMonoidAlgebra.liftNCAlgHom (ev_poly)
      { toFun := fun _ => (1 : K), map_one' := rfl, map_mul' := fun _ _ => (one_mul 1).symm }
      (fun _ _ => mul_comm _ _)
  have hev_surj : Function.Surjective ev := fun c => ⟨algebraMap K L0 c, ev.commutes c⟩
  let M_L : Ideal L0 := RingHom.ker ev.toRingHom
  have hM_L : M_L.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev.toRingHom hev_surj
  let M_R : Ideal (cartanFace d J) := M_L.comap ψ0.toRingHom
  have hM_R : M_R.IsMaximal := by
    have hsurj : Function.Surjective (ev.comp ψ0).toRingHom :=
      fun c => ⟨algebraMap K (cartanFace d J) c, (ev.comp ψ0).commutes c⟩
    exact RingHom.ker_isMaximal_of_surjective (ev.comp ψ0).toRingHom hsurj
  let M_P : Ideal P_all := M_L.comap φ0.toRingHom
  have hM_P : M_P.IsMaximal := by
    have hsurj : Function.Surjective (ev.comp φ0).toRingHom :=
      fun c => ⟨algebraMap K P_all c, (ev.comp φ0).commutes c⟩
    exact RingHom.ker_isMaximal_of_surjective (ev.comp φ0).toRingHom hsurj
  have hdim_R := Local.closed_point_dim K M_R
  have hdim_P := Local.closed_point_dim K M_P
  have hloc_R := local_dim_of_away ψ0.toRingHom hψ0_inj zJ hzJ_unit hψ0_surj M_L M_R rfl
  have hloc_P := local_dim_of_away φ0.toRingHom hφ0_inj T_prod hT_unit hφ0_surj M_L M_P rfl
  have hpoly_dim : ringKrullDim P_all = ↑(Nat.card I) :=
    (Local.finite_point_dim (RingHom.id P_all) Function.injective_id
      (by change Module.Finite P_all P_all; infer_instance) M_P).2
  have hcard_I : Nat.card I = D_J d J := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    have hsub_le : subsystem d J ⊆ d.roots := subsystem_subset d J
    have hout_card : (outRoots d J).card = d.N - N_J d J := by
      rw [outRoots, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_le]
      rfl
    rw [hout_card, D_J]
  calc ringKrullDim (cartanFace d J)
      = ringKrullDim (Localization.AtPrime M_R) := hdim_R.symm
    _ = ringKrullDim (Localization.AtPrime M_L) := hloc_R
    _ = ringKrullDim (Localization.AtPrime M_P) := hloc_P.symm
    _ = ringKrullDim P_all := hdim_P
    _ = ↑(Nat.card I) := hpoly_dim
    _ = ↑(D_J d J) := by rw [hcard_I]

end FaceDimension

/-! ### Part 5: Proposition `prop:cartan` on `cartanFace d J` (pairing, Gorenstein, canonical shift) -/

section FacePropCartan

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Unconditional height lower bound: `D_J d J ≤ d.height (deltaFace d J)` for every
opposition-stable `J`. -/
theorem D_J_le_height_deltaFace (hs : d.RootSupport) (hno : d.NoDouble) (o : d.Opposes)
    (hJ : OppositionStable d J) :
    (D_J d J : ℤ) ≤ d.height (deltaFace d J) := by
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  have hδ := deltaFace_mem_face hs hno o hJ
  have hheight : d.height (deltaFace d J) =
      ∑ β ∈ d.roots, Lattice.pair (deltaFace d J) (d.coroot β) := by
    change Lattice.pair (deltaFace d J) d.twiceRho = _
    rw [Data.twiceRho, Lattice.pair_sum]
  have hsub : subsystem d J ⊆ d.roots := subsystem_subset d J
  have hsplit : ∑ β ∈ d.roots, Lattice.pair (deltaFace d J) (d.coroot β) =
      ∑ β ∈ outRoots d J, Lattice.pair (deltaFace d J) (d.coroot β) := by
    rw [outRoots, ← Finset.sum_sdiff hsub]
    have hzero : ∑ β ∈ subsystem d J, Lattice.pair (deltaFace d J) (d.coroot β) = 0 :=
      Finset.sum_eq_zero fun β hβ => pair_eq_zero_of_mem_subsystem hJroot hδ.1.2 hβ
    rw [hzero, add_zero]
  have hsimp_sub : simpleRoots d.roots \ J ⊆ outRoots d J := by
    intro α hα
    obtain ⟨hαs, hαJ⟩ := Finset.mem_sdiff.mp hα
    refine Finset.mem_sdiff.mpr ⟨(mem_simpleRoots.mp hαs).1, fun hmem => hαJ ?_⟩
    have hsub_sr := (subsystem_is_subsystem hs hJ.1).2
    rw [← hsub_sr, mem_simpleRoots]
    refine ⟨hmem, fun a ha b hb heq => (mem_simpleRoots.mp hαs).2 a
      (subsystem_subset d J ha) b (subsystem_subset d J hb) heq⟩
  have hsum_ge : ∑ β ∈ outRoots d J, Lattice.pair (deltaFace d J) (d.coroot β) ≥
      ((outRoots d J).card : ℤ) + ((simpleRoots d.roots \ J).card : ℤ) := by
    have hterm : ∀ β ∈ outRoots d J,
        (1 : ℤ) + (if β ∈ simpleRoots d.roots \ J then 1 else 0) ≤
          Lattice.pair (deltaFace d J) (d.coroot β) := by
      intro β hβ
      by_cases hβs : β ∈ simpleRoots d.roots \ J
      · rw [ite_eq_left hβs]
        have := hδ.2 β hβs
        omega
      · rw [ite_eq_right hβs, add_zero]
        have := deltaFace_pair_pos hs hno o hJ hβ
        omega
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsimp_sub,
      Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1
  have hr_le : r_J d J ≤ (simpleRoots d.roots \ J).card :=
    Finset.card_image_le
  have hout_card : (outRoots d J).card = d.N - N_J d J := by
    rw [outRoots, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; rfl
  have hN_le : N_J d J ≤ d.N := Finset.card_le_card hsub
  rw [hheight, hsplit, D_J]
  omega

/-- Doubled height grading `2 * d.height` on `cartanFace d J` (used for the Rees filtration). -/
abbrev faceDoubleHeightPart (q : ℤ) (x : cartanFace d J) : Prop :=
  x ∈ cartanFacePiece d J (fun a => 2 * d.height a) q

def faceDoubleHeightGrading :
    Regular.Grading (algebraMap K (cartanFace d J)) (faceDoubleHeightPart d J) :=
  Indexed.grading (cartanFaceFamily d J) (fun i => 2 * d.height i.val)
    (fun i j => by change 2 * d.height (i.val + j.val) = _; rw [d.height_add, mul_add])
    (fun i => by have : 0 ≤ d.height i.val := d.height_nonneg (faceToΛ d J i); omega)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cartanFace_connected_of_zero [IsDomain (cartanFace d J)]
    (f : F.P → ℤ) (L : Regular.Grading (algebraMap K (cartanFace d J))
      (fun q x => x ∈ cartanFacePiece d J f q))
    (h : ∀ i : face d J, f i.val = 0 → i = 0)
    (hf : Module.Finite K (d.nabla 0)) :
    Free.Connected K (fun q x => x ∈ cartanFacePiece d J f q) := by
  apply Free.connected_of_finite L
  let p : L.part 0 →ₗ[K] d.nabla 0 :=
    ((cartanFaceFamily d J).component 0).comp (L.part 0).subtype
  apply Module.Finite.of_injective p
  intro x y he
  apply Subtype.ext
  apply Indexed.ext
  intro i
  by_cases h0 : f i.val = 0
  · rw [h i h0]
    exact congrArg (fun z : d.nabla 0 => z.val) he
  · exact (x.property i h0).trans (y.property i h0).symm

theorem faceHeight_connected (red : G.Reductive) :
    Free.Connected K (faceHeightPart d J) := by
  let := cartanFace_domain d red (J := J)
  obtain ⟨_, _, hex, hf, _⟩ := d.cartan_inputs red
  exact cartanFace_connected_of_zero d J d.height (faceHeightGrading d J)
    (fun i hi => Subtype.ext (congrArg (Subtype.val : d.Λ → F.P)
      (hex.height_eq_zero.mp (show d.height (faceToΛ d J i).val = 0 from hi)))) hf

theorem faceDegree_connected (red : G.Reductive) :
    Free.Connected K (faceDegreePart d J) := by
  let := cartanFace_domain d red (J := J)
  obtain ⟨_, _, hex, hf, _⟩ := d.cartan_inputs red
  exact cartanFace_connected_of_zero d J d.degree (faceDegreeGrading d J)
    (fun i hi => Subtype.ext (congrArg (Subtype.val : d.Λ → F.P)
      (hex.degree_eq_zero.mp (show d.degree (faceToΛ d J i).val = 0 from hi)))) hf

theorem faceDoubleHeight_connected (red : G.Reductive) :
    Free.Connected K (faceDoubleHeightPart d J) := by
  let := cartanFace_domain d red (J := J)
  obtain ⟨_, _, hex, hf, _⟩ := d.cartan_inputs red
  exact cartanFace_connected_of_zero d J (fun a => 2 * d.height a) (faceDoubleHeightGrading d J)
    (fun i hi => Subtype.ext (congrArg (Subtype.val : d.Λ → F.P)
      (hex.height_eq_zero.mp (show d.height (faceToΛ d J i).val = 0 by
        change 2 * d.height (faceToΛ d J i).val = 0 at hi; omega)))) hf

/-- Exact Artinian pairing & shift identity in the height grading on `cartanFace d J`. -/
theorem cartanFace_height_pairing (red : G.Reductive) (hJ : OppositionStable d J)
    {m : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {r : σ → cartanFace d J}
    (hr : Free.System K (faceHeightPart d J) m r) :
    Regular.Chain r ∅ ∧ ∃ N : ℕ, Regular.PairingAt K r (faceHeightPart d J) N ∧
      m * D_J d J = (d.height (deltaFace d J)).toNat + N := by
  let := cartanFace_domain d red (J := J)
  obtain ⟨f, hf, hsh, _⟩ := cartanFace_exhaustive J red hJ
  obtain ⟨hchain, N, hpair, hdeg⟩ :=
    Vertex.FRegular.pairing_degree (faceHeightGrading d J) (faceHeight_connected d J red) hf hsh hr
  have hcard : Fintype.card σ = D_J d J := by
    have h1 := hr.dimension
    rw [Nat.card_eq_fintype_card, cartanFace_dim d J red hJ] at h1
    exact_mod_cast h1.symm
  rw [hcard] at hdeg
  exact ⟨hchain, N, hpair, hdeg⟩

/-- Exact Artinian pairing & shift identity in the degree grading on `cartanFace d J`. -/
theorem cartanFace_degree_pairing (red : G.Reductive) (hJ : OppositionStable d J)
    {m : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {r : σ → cartanFace d J}
    (hr : Free.System K (faceDegreePart d J) m r) :
    Regular.Chain r ∅ ∧ ∃ N : ℕ, Regular.PairingAt K r (faceDegreePart d J) N ∧
      m * D_J d J = (d.degree (deltaFace d J)).toNat + N := by
  let := cartanFace_domain d red (J := J)
  obtain ⟨f, hf, _, hsd⟩ := cartanFace_exhaustive J red hJ
  obtain ⟨hchain, N, hpair, hdeg⟩ :=
    Vertex.FRegular.pairing_degree (faceDegreeGrading d J) (faceDegree_connected d J red) hf hsd hr
  have hcard : Fintype.card σ = D_J d J := by
    have h1 := hr.dimension
    rw [Nat.card_eq_fintype_card, cartanFace_dim d J red hJ] at h1
    exact_mod_cast h1.symm
  rw [hcard] at hdeg
  exact ⟨hchain, N, hpair, hdeg⟩

theorem cartanFace_height_residuePairing (red : G.Reductive) (hJ : OppositionStable d J) :
    Free.ResiduePairing K (faceHeightPart d J) := by
  intro m σ _ _ r hr
  obtain ⟨hchain, N, hpair, _⟩ := cartanFace_height_pairing d J red hJ hr
  exact ⟨hchain, N, hpair⟩

theorem cartanFace_degree_residuePairing (red : G.Reductive) (hJ : OppositionStable d J) :
    Free.ResiduePairing K (faceDegreePart d J) := by
  intro m σ _ _ r hr
  obtain ⟨hchain, N, hpair, _⟩ := cartanFace_degree_pairing d J red hJ hr
  exact ⟨hchain, N, hpair⟩

theorem cartanFace_height_boundedPairing (red : G.Reductive) (hJ : OppositionStable d J) :
    Free.BoundedPairing K (faceHeightPart d J) := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p := rank.ordinary red hr_nd
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  have hle : (D_J d J : ℤ) ≤ d.height (deltaFace d J) :=
    D_J_le_height_deltaFace d J hsp.support hr_nd p.opposes hJ
  intro m σ _ _ r hr
  obtain ⟨hchain, N, hpair, hdeg⟩ := cartanFace_height_pairing d J red hJ hr
  have hcard : Fintype.card σ = D_J d J := by
    have h1 := hr.dimension
    rw [Nat.card_eq_fintype_card, cartanFace_dim d J red hJ] at h1
    exact_mod_cast h1.symm
  refine ⟨hchain, N, ?_, hpair⟩
  rw [hcard, Nat.sub_mul, one_mul]
  have hle_nat : D_J d J ≤ (d.height (deltaFace d J)).toNat := by omega
  omega

/-- Canonical increasing filtration on any positively `ℤ`-graded `K`-algebra `G` whose associated
graded is isomorphic to the algebra itself with the exact same grading. -/
def gradedFiltration {R : Type} [CommRing R] [Algebra K R] {H : ℤ → R → Prop}
    (G : Regular.Grading (algebraMap K R) H) : Increasing K R where
  space m :=
    { carrier := {x | ∀ q : ℤ, m < q → G.proj q x = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {x y} hx hy q hq => by rw [map_add, hx q hq, hy q hq, add_zero]
      smul_mem' := fun c x hx q hq => by rw [G.smul, hx q hq, smul_zero] }
  one := fun q hq => by
    have h1 : H 0 1 := by simpa only [map_one] using G.scalar 1
    rw [G.on_pure h1 q, ite_eq_right (by omega)]
  mul := fun {m n x y} hx hy q hq => by
    obtain ⟨S, hS⟩ := G.decompose x
    obtain ⟨T, hT⟩ := G.decompose y
    rw [← hS, ← hT, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : m < i
    · rw [hx i hi, zero_mul, map_zero]
    · by_cases hj : n < j
      · rw [hy j hj, mul_zero, map_zero]
      · rw [G.on_pure (G.multiply (G.homogeneous i x) (G.homogeneous j y)) q,
          ite_eq_right (by omega)]
  mono := fun _ _ hmn _ hx q hq => hx q (lt_of_le_of_lt hmn hq)
  exhaustive := fun x => by
    obtain ⟨S, hS⟩ := G.decompose x
    by_cases hSn : S.Nonempty
    · refine ⟨S.sup' hSn id, fun q hq => ?_⟩
      rw [← hS, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [G.on_pure (G.homogeneous i x) q]
      have hle : i ≤ S.sup' hSn id := Finset.le_sup' id hi
      exact ite_eq_right (by omega)
    · refine ⟨0, fun q _ => ?_⟩
      have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSn
      rw [hS0, Finset.sum_empty] at hS
      rw [← hS, map_zero]

/-- Associated graded comparison `(gradedFiltration G).Gr ≃ₐ[K] R` matching `grade q` with `H q`. -/
def gradedFiltration_comparison {R : Type} [CommRing R] [Algebra K R] {H : ℤ → R → Prop}
    (G : Regular.Grading (algebraMap K R) H) :
    Transfer.Height K (gradedFiltration G) H := by
  let W := gradedFiltration G
  have hbot : W.space (-1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨S, hS⟩ := G.decompose x
    rw [← hS]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q < 0
    · exact G.positive hq (G.homogeneous q x)
    · exact hx q (by omega)
  have hpure_mem : ∀ (q : ℤ) {x : R}, H q x → x ∈ W.space q := fun q x hx r hr => by
    rw [G.on_pure hx r, ite_eq_right (by omega)]
  have hsub_mem : ∀ (m : ℤ) {x : R}, x ∈ W.space m → x - G.proj m x ∈ W.space (m - 1) := by
    intro m x hx q hq
    rw [map_sub, G.on_pure (G.homogeneous m x) q]
    by_cases hqm : q = m
    · subst hqm; rw [ite_eq_left rfl, sub_self]
    · rw [ite_eq_right hqm, sub_zero]; exact hx q (by omega)
  have hproj_mul : ∀ (m n : ℤ) (x : W.space m) (y : W.space n),
      G.proj (m + n) (x.val * y.val) = G.proj m x.val * G.proj n y.val := by
    intro m n x y
    let x' := x.val - G.proj m x.val
    let y' := y.val - G.proj n y.val
    have hx' : x' ∈ W.space (m - 1) := hsub_mem m x.property
    have hy' : y' ∈ W.space (n - 1) := hsub_mem n y.property
    have hxm : G.proj m x.val ∈ W.space m := hpure_mem m (G.homogeneous m x.val)
    have hyn : G.proj n y.val ∈ W.space n := hpure_mem n (G.homogeneous n y.val)
    have hdecomp : x.val * y.val =
        G.proj m x.val * G.proj n y.val +
        (G.proj m x.val * y' + x' * G.proj n y.val + x' * y') := by
      dsimp only [x', y']; ring
    have herr : G.proj m x.val * y' + x' * G.proj n y.val + x' * y' ∈ W.space (m + n - 1) := by
      refine (W.space _).add_mem ((W.space _).add_mem ?_ ?_) ?_
      · exact W.mono (by omega : m + (n - 1) ≤ m + n - 1) (W.mul hxm hy')
      · exact W.mono (by omega : (m - 1) + n ≤ m + n - 1) (W.mul hx' hyn)
      · exact W.mono (by omega : (m - 1) + (n - 1) ≤ m + n - 1) (W.mul hx' hy')
    rw [hdecomp, map_add, herr (m + n) (by omega), add_zero]
    exact G.fixed (G.multiply (G.homogeneous m x.val) (G.homogeneous n y.val))
  let topFun : W.rees → R := fun a => ∑ m ∈ a.val.coeff.support, G.proj m (a.val.coeff m)
  have htop_add : ∀ a b : W.rees, topFun (a + b) = topFun a + topFun b := fun a b => by
    let S := a.val.coeff.support ∪ b.val.coeff.support
    have haS : a.val.coeff.support ⊆ S := Finset.subset_union_left
    have hbS : b.val.coeff.support ⊆ S := Finset.subset_union_right
    have habS : (a + b).val.coeff.support ⊆ S := by
      intro m hm
      have hne : (a.val + b.val).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
      by_cases ha0 : a.val.coeff m = 0
      · rw [ha0, zero_add] at hne; exact hbS (Finsupp.mem_support_iff.mpr hne)
      · exact haS (Finsupp.mem_support_iff.mpr ha0)
    dsimp only [topFun]
    rw [Finset.sum_subset habS (fun m _ hm => by rw [Finsupp.notMem_support_iff.mp hm, map_zero]),
      Finset.sum_subset haS (fun m _ hm => by rw [Finsupp.notMem_support_iff.mp hm, map_zero]),
      Finset.sum_subset hbS (fun m _ hm => by rw [Finsupp.notMem_support_iff.mp hm, map_zero]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    change G.proj m ((a.val + b.val).coeff m) = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  have htop_incl : ∀ (m : ℤ) (x : W.space m),
      topFun (W.toIndexedAlgebra.incl m x) = G.proj m x.val := by
    intro m x
    have hsub : (W.toIndexedAlgebra.incl m x).val.coeff.support ⊆ {m} := by
      intro k hk
      rw [Finset.mem_singleton]
      by_contra hkm
      apply Finsupp.mem_support_iff.mp hk
      change (AddMonoidAlgebra.single m x.val).coeff k = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkm]
    dsimp only [topFun]
    rw [Finset.sum_subset hsub (fun k _ hk => by
      rw [Finsupp.notMem_support_iff.mp hk, map_zero]), Finset.sum_singleton]
    change G.proj m ((AddMonoidAlgebra.single m x.val).coeff m) = G.proj m x.val
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  let topRees : W.rees →ₐ[K] R :=
    { toFun := topFun
      map_zero' := by simp [topFun]
      map_one' := by
        rw [← W.toIndexedAlgebra.incl_unit, htop_incl]
        exact G.fixed (by simpa only [map_one] using G.scalar 1)
      map_add' := htop_add
      map_mul' := fun a b => by
        induction a using W.toIndexedAlgebra.induction with
        | zero => rw [zero_mul]; simp [topFun]
        | add a₁ a₂ ih₁ ih₂ => rw [add_mul, htop_add, ih₁, ih₂, ← add_mul, htop_add]
        | hom m x =>
          induction b using W.toIndexedAlgebra.induction with
          | zero => rw [mul_zero]; simp [topFun]
          | add b₁ b₂ ih₁ ih₂ => rw [mul_add, htop_add, ih₁, ih₂, ← mul_add, htop_add]
          | hom n y =>
            rw [W.toIndexedAlgebra.incl_mul, htop_incl, htop_incl, htop_incl]
            exact hproj_mul m n x y
      commutes' := fun c => by
        have h1 : algebraMap K W.rees c = W.toIndexedAlgebra.incl 0
            ⟨algebraMap K R c, hpure_mem 0 (G.scalar c)⟩ := by
          rw [Algebra.algebraMap_eq_smul_one, ← W.toIndexedAlgebra.incl_unit, ← map_smul]
          congr 1; apply Subtype.ext
          change c • (1 : R) = algebraMap K R c
          exact (Algebra.algebraMap_eq_smul_one c).symm
        rw [h1, htop_incl]
        exact G.fixed (G.scalar c) }
  have hshift_ker : ∀ a ∈ W.shift, topRees a = 0 := fun a ha => by
    change ∑ m ∈ a.val.coeff.support, G.proj m (a.val.coeff m) = 0
    refine Finset.sum_eq_zero fun m _ => ha m m (by omega)
  let toGr : W.Gr →ₐ[K] R := Ideal.Quotient.liftₐ W.shift topRees hshift_ker
  have htoGr_term : ∀ (m : ℤ) (x : W.space m), toGr (W.term m x) = G.proj m x.val :=
    fun m x => htop_incl m x
  have hbij : Function.Bijective toGr := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := W.proj_surjective z
      change Ideal.Quotient.mk W.shift a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      intro m
      have hpm : G.proj m (a.val.coeff m) = 0 := by
        have h0 := congrArg (G.proj m) hz
        change G.proj m (∑ k ∈ a.val.coeff.support, G.proj k (a.val.coeff k)) = G.proj m 0 at h0
        rw [map_zero, map_sum] at h0
        by_cases hm : m ∈ a.val.coeff.support
        · rw [Finset.sum_eq_single_of_mem m hm] at h0
          · rwa [G.on_pure (G.homogeneous m _) m, ite_eq_left rfl] at h0
          · intro k _ hkm
            rw [G.on_pure (G.homogeneous k _) m, ite_eq_right (Ne.symm hkm)]
        · rw [Finsupp.notMem_support_iff.mp hm, map_zero]
      intro q hq
      by_cases hqm : q = m
      · subst hqm; exact hpm
      · exact a.property m q (by omega)
    · intro x
      obtain ⟨S, hS⟩ := G.decompose x
      refine ⟨∑ q ∈ S, W.term q ⟨G.proj q x, hpure_mem q (G.homogeneous q x)⟩, ?_⟩
      rw [map_sum]
      conv_rhs => rw [← hS]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [htoGr_term, G.on_pure (G.homogeneous q x) q, ite_eq_left rfl]
  let e : W.Gr ≃ₐ[K] R := AlgEquiv.ofBijective toGr hbij
  refine ⟨e.symm, hbot, fun q z => ?_⟩
  constructor
  · intro hq
    refine ⟨⟨z, hpure_mem q hq⟩, e.injective ?_⟩
    rw [e.apply_symm_apply]
    change toGr (W.term q ⟨z, _⟩) = z
    rw [htoGr_term, G.fixed hq]
  · rintro ⟨x, hx⟩
    have hzx : z = toGr (W.term q x) := by
      have := congrArg e hx.symm
      rwa [e.apply_symm_apply] at this
    rw [hzx, htoGr_term]
    exact G.homogeneous q x.val

/-- `cartanFace d J` is Gorenstein for EVERY opposition-stable `J`. -/
theorem cartanFace_gorenstein (red : G.Reductive) (hJ : OppositionStable d J) :
    Gorenstein (cartanFace d J) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact (gradedFiltration_comparison (faceHeightGrading d J)).gorenstein_from_residue
    (faceHeightGrading d J) (faceHeight_connected d J red)
    (cartanFace_height_residuePairing d J red hJ)

/-- Unconditional canonical module generator with exact shift `-h(δ_J)` on `cartanFace d J`
in the height grading for EVERY opposition-stable `J` (`prop:cartan`, `ℓ = h`). -/
theorem cartanFace_height_canonical (red : G.Reductive) (hJ : OppositionStable d J) :
    ∃ e : Canonical.Omega (faceHeightGrading d J).indexed (D_J d J) (d.height (deltaFace d J)),
      Canonical.Generates e := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p := rank.ordinary red hr_nd
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  have hδ : deltaFace d J ∈ face d J := (deltaFace_mem_face hsp.support hr_nd p.opposes hJ).1
  have hht_nonneg : 0 ≤ d.height (deltaFace d J) :=
    d.height_nonneg (faceToΛ d J ⟨deltaFace d J, hδ⟩)
  have hle : (D_J d J : ℤ) ≤ d.height (deltaFace d J) :=
    D_J_le_height_deltaFace d J hsp.support hr_nd p.opposes hJ
  obtain ⟨m, σ, hσ, r, hr⟩ := Free.system_exists (faceHeightGrading d J) (faceHeight_connected d J red)
  obtain ⟨hchain, N, hpair, hdeg⟩ := cartanFace_height_pairing d J red hJ hr
  have hcard : Fintype.card σ = D_J d J := by
    have h1 := hr.dimension
    rw [Nat.card_eq_fintype_card, cartanFace_dim d J red hJ] at h1
    exact_mod_cast h1.symm
  have hN_le : N ≤ (m - 1) * Fintype.card σ := by
    rw [hcard, Nat.sub_mul, one_mul]
    have hle_nat : D_J d J ≤ (d.height (deltaFace d J)).toNat := by omega
    omega
  let := hr.finite_residue
  obtain ⟨B, hB, w, g, P, b, τ, hwb, hsym⟩ :=
    Free.presentation_of_pairing_at (faceHeightGrading d J) hr.pos hr.degree hchain hpair hN_le
  have hp : (w b : ℤ) + d.height (deltaFace d J) = (m : ℤ) * Fintype.card σ := by
    rw [hwb, hcard]
    have h1 : ((m * D_J d J : ℕ) : ℤ) = ((d.height (deltaFace d J)).toNat + N : ℕ) :=
      congrArg (Nat.cast : ℕ → ℤ) hdeg
    push_cast at h1
    rw [Int.toNat_of_nonneg hht_nonneg] at h1
    omega
  have hcan := Vertex.Duality.canonical (U := (faceHeightGrading d J).indexed) P
    (faceHeightGrading d J) hsym hp
  rwa [hcard] at hcan

/-- Canonical module generator with exact shift `-d(δ_J)` on `cartanFace d J` in the degree
grading whenever `D_J d J ≤ d.degree (deltaFace d J)` (e.g. `J = ∅` and `J = simpleRoots d.roots`;
the exact shift equation `m * D_J = d(δ_J) + N` itself holds unconditionally via
`cartanFace_degree_pairing`). -/
theorem cartanFace_degree_canonical (red : G.Reductive) (hJ : OppositionStable d J)
    (hbound : (D_J d J : ℤ) ≤ d.degree (deltaFace d J)) :
    ∃ e : Canonical.Omega (faceDegreeGrading d J).indexed (D_J d J) (d.degree (deltaFace d J)),
      Canonical.Generates e := by
  let := red.domain
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨rank, hr_nd⟩ := root_structure K G red F d
  let p := rank.ordinary red hr_nd
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr_nd
  have hδ : deltaFace d J ∈ face d J := (deltaFace_mem_face hsp.support hr_nd p.opposes hJ).1
  have hdeg_nonneg : 0 ≤ d.degree (deltaFace d J) :=
    d.degree_nonneg (faceToΛ d J ⟨deltaFace d J, hδ⟩)
  obtain ⟨m, σ, hσ, r, hr⟩ := Free.system_exists (faceDegreeGrading d J) (faceDegree_connected d J red)
  obtain ⟨hchain, N, hpair, hdeg⟩ := cartanFace_degree_pairing d J red hJ hr
  have hcard : Fintype.card σ = D_J d J := by
    have h1 := hr.dimension
    rw [Nat.card_eq_fintype_card, cartanFace_dim d J red hJ] at h1
    exact_mod_cast h1.symm
  have hN_le : N ≤ (m - 1) * Fintype.card σ := by
    rw [hcard, Nat.sub_mul, one_mul]
    have hle_nat : D_J d J ≤ (d.degree (deltaFace d J)).toNat := by omega
    omega
  let := hr.finite_residue
  obtain ⟨B, hB, w, g, P, b, τ, hwb, hsym⟩ :=
    Free.presentation_of_pairing_at (faceDegreeGrading d J) hr.pos hr.degree hchain hpair hN_le
  have hp : (w b : ℤ) + d.degree (deltaFace d J) = (m : ℤ) * Fintype.card σ := by
    rw [hwb, hcard]
    have h1 : ((m * D_J d J : ℕ) : ℤ) = ((d.degree (deltaFace d J)).toNat + N : ℕ) :=
      congrArg (Nat.cast : ℕ → ℤ) hdeg
    push_cast at h1
    rw [Int.toNat_of_nonneg hdeg_nonneg] at h1
    omega
  have hcan := Vertex.Duality.canonical (U := (faceDegreeGrading d J).indexed) P
    (faceDegreeGrading d J) hsym hp
  rwa [hcard] at hcan

end FacePropCartan

/-! ### Part 6: Filtered transfer to `R`, `Polynomial R`, and the height Rees algebra `W.rees` -/

section GeneralFiltrationTransfer

variable {K C R : Type} [Field K] [CommRing C] [CommRing R] [Algebra K C] [Algebra K R]

/-- Finite generation over `K` lifts across a positive height comparison `E : Transfer.Height K W H`. -/
theorem finiteType_of_height [IsAlgClosed K] [IsDomain C] [Algebra.FiniteType K C]
    {H : ℤ → C → Prop} {W : Increasing K R}
    (E : Transfer.Height K W H) (G : Regular.Grading (algebraMap K C) H)
    (hc : Free.Connected K H) : Algebra.FiniteType K R := by
  obtain ⟨m, σ, hσ, r, hr⟩ := Free.system_exists G hc
  choose s hs using fun i => E.representative (hr.degree i)
  have hfin : (MvPolynomial.aeval (R := K) s).toRingHom.Finite := E.finite hr hs G
  let : Algebra (Poly σ K) R := (MvPolynomial.aeval (R := K) s).toRingHom.toAlgebra
  have : IsScalarTower K (Poly σ K) R :=
    IsScalarTower.of_algebraMap_eq fun c => ((MvPolynomial.aeval (R := K) s).commutes c).symm
  have : Module.Finite (Poly σ K) R := hfin
  have hft_SR : Algebra.FiniteType (Poly σ K) R := by
    obtain ⟨T, hT⟩ := (hfin : Module.Finite (Poly σ K) R)
    refine ⟨⟨T, eq_top_iff.mpr fun x _ => ?_⟩⟩
    have hx : x ∈ Submodule.span (Poly σ K) (T : Set R) := by rw [hT]; trivial
    exact Submodule.span_induction (fun y hy => Algebra.subset_adjoin hy)
      (Subalgebra.zero_mem _) (fun _ _ _ _ ha hb => Subalgebra.add_mem _ ha hb)
      (fun p y _ hy => Subalgebra.smul_mem _ hy p) hx
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K (Poly σ K)) hft_SR

/-- Increasing filtration on `Polynomial R` induced by `W : Increasing K R`, giving `X` degree `1`. -/
def polyFiltration (W : Increasing K R) : Increasing K (Polynomial R) where
  space q :=
    { carrier := {p : Polynomial R | ∀ n : ℕ, p.coeff n ∈ W.space (q - (n : ℤ))}
      zero_mem' := fun n => by rw [Polynomial.coeff_zero]; exact (W.space _).zero_mem
      add_mem' := fun hp hq n => by
        rw [Polynomial.coeff_add]; exact (W.space _).add_mem (hp n) (hq n)
      smul_mem' := fun c p hp n => by
        rw [AddMonoidAlgebra.coeff_smul_apply]; exact (W.space _).smul_mem c (hp n) }
  one := fun n => by
    rw [Polynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp [W.one]
    · rw [ite_eq_right hn]; exact (W.space _).zero_mem
  mul := fun {i j p r} hp hr n => by
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hsum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
    rw [show i + j - (n : ℤ) = (i - (k.1 : ℤ)) + (j - (k.2 : ℤ)) by omega]
    exact W.mul (hp k.1) (hr k.2)
  mono := fun {i j} hij p hp n => W.mono (by omega) (hp n)
  exhaustive := fun p => by
    choose m hm using fun n => W.exhaustive (p.coeff n)
    let M : ℕ := p.coeff.support.sup (fun n => (m n).toNat + n)
    refine ⟨(M : ℤ), fun n => ?_⟩
    by_cases hn : n ∈ p.coeff.support
    · have hle : (m n).toNat + n ≤ M := Finset.le_sup (f := fun k => (m k).toNat + k) hn
      exact W.mono (by omega) (hm n)
    · rw [Finsupp.notMem_support_iff.mp hn]
      exact (W.space _).zero_mem

/-- The associated graded algebra of `polyFiltration W` is canonically `Polynomial C` with grading
`Adjoin.piece H`. -/
def polyFiltration_comparison {H : ℤ → C → Prop} {W : Increasing K R}
    (E : Transfer.Height K W H) (G : Regular.Grading (algebraMap K C) H) :
    Transfer.Height K (polyFiltration W) (Adjoin.piece H) := by
  let PW := polyFiltration W
  have hbot : PW.space (-1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro p hp
    apply Vertex.FRegular.polynomial_ext
    intro n
    have hmem : p.coeff n ∈ W.space (-1) := W.mono (by omega) (hp n)
    rw [E.bottom, Submodule.mem_bot] at hmem
    exact hmem.trans (Polynomial.coeff_zero n).symm
  have hterm_eq : ∀ {a b : ℤ} {x y : R} (hab : a = b) (hxy : x = y)
      (ha : x ∈ W.space a) (hb : y ∈ W.space b),
      W.term a ⟨x, ha⟩ = W.term b ⟨y, hb⟩ := fun hab hxy _ _ => by subst hab; subst hxy; rfl
  let coeffAt (q : ℤ) (p : PW.space q) (n : ℕ) : C :=
    E.equiv.symm (W.term (q - (n : ℤ)) ⟨p.val.coeff n, p.property n⟩)
  let onPiece (q : ℤ) : PW.space q →ₗ[K] Polynomial C :=
    { toFun := fun p => AddMonoidAlgebra.ofCoeff
        (Finsupp.onFinset p.val.coeff.support (coeffAt q p) (fun n hn =>
          Finsupp.mem_support_iff.mpr fun h0 => hn (by
            dsimp only [coeffAt]
            have hz : (⟨p.val.coeff n, p.property n⟩ : W.space (q - (n : ℤ))) = 0 := Subtype.ext h0
            rw [hz, map_zero, map_zero])))
      map_add' := fun p₁ p₂ => Vertex.FRegular.polynomial_ext fun n => by
        change coeffAt q (p₁ + p₂) n = coeffAt q p₁ n + coeffAt q p₂ n
        dsimp only [coeffAt]
        rw [← map_add E.equiv.symm, ← map_add (W.term (q - (n : ℤ)))]
        congr 2
      map_smul' := fun c p => Vertex.FRegular.polynomial_ext fun n => by
        change coeffAt q (c • p) n = c • coeffAt q p n
        dsimp only [coeffAt]
        rw [← map_smul E.equiv.symm, ← map_smul (W.term (q - (n : ℤ)))]
        congr 2 }
  have honPiece_coeff : ∀ (q : ℤ) (p : PW.space q) (n : ℕ),
      (onPiece q p).coeff n = E.equiv.symm (W.term (q - (n : ℤ)) ⟨p.val.coeff n, p.property n⟩) :=
    fun _ _ _ => rfl
  have honPiece_hom : ∀ (q : ℤ) (p : PW.space q), Adjoin.piece H q (onPiece q p) := by
    intro q p n
    rw [honPiece_coeff, E.grade, E.equiv.apply_symm_apply]
    exact ⟨⟨p.val.coeff n, p.property n⟩, rfl⟩
  have honPiece_mul : ∀ (i j : ℤ) (p : PW.space i) (r : PW.space j),
      onPiece (i + j) ⟨p.val * r.val, PW.mul p.property r.property⟩ =
        onPiece i p * onPiece j r := by
    intro i j p r
    apply Vertex.FRegular.polynomial_ext
    intro n
    rw [honPiece_coeff]
    conv_rhs => rw [Polynomial.coeff_mul]
    have hsum_mem : (⟨(p.val * r.val).coeff n, PW.mul p.property r.property n⟩ :
        W.space (i + j - (n : ℤ))) =
        ∑ k ∈ (Finset.antidiagonal n).attach,
          ⟨p.val.coeff k.1.1 * r.val.coeff k.1.2, by
            have hk : k.1.1 + k.1.2 = n := Finset.mem_antidiagonal.mp k.2
            rw [show i + j - (n : ℤ) = (i - (k.1.1 : ℤ)) + (j - (k.1.2 : ℤ)) by omega]
            exact W.mul (p.property k.1.1) (r.property k.1.2)⟩ := by
      apply Subtype.ext
      dsimp only
      rw [Polynomial.coeff_mul, Submodule.coe_sum, ← Finset.sum_attach (Finset.antidiagonal n)]
    rw [hsum_mem, map_sum, map_sum, ← Finset.sum_attach (Finset.antidiagonal n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1.1 + k.1.2 = n := Finset.mem_antidiagonal.mp k.2
    rw [honPiece_coeff, honPiece_coeff, ← map_mul E.equiv.symm, W.term_mul]
    congr 1
    exact hterm_eq (by omega) rfl _ _
  have honPiece_one : onPiece 0 ⟨1, PW.one⟩ = 1 := by
    apply Vertex.FRegular.polynomial_ext; intro n
    rw [honPiece_coeff]
    conv_rhs => rw [Polynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl]
      have h1 : W.term ((0 : ℤ) - ((0 : ℕ) : ℤ)) ⟨(1 : Polynomial R).coeff 0, PW.one 0⟩ =
          W.term 0 ⟨1, W.one⟩ :=
        hterm_eq (by omega) (by rw [Polynomial.coeff_one, ite_eq_left rfl]) _ _
      rw [h1, W.term_one, map_one]
    · rw [ite_eq_right hn]
      have h0 : (⟨(1 : Polynomial R).coeff n, PW.one n⟩ : W.space ((0 : ℤ) - (n : ℤ))) = 0 :=
        Subtype.ext (by dsimp only; rw [Polynomial.coeff_one, ite_eq_right hn]; rfl)
      rw [h0, map_zero, map_zero]
  let topFun (a : PW.rees) : Polynomial C :=
    ∑ q ∈ a.val.coeff.support, onPiece q ⟨a.val.coeff q, a.property q⟩
  have htop_add : ∀ a b : PW.rees, topFun (a + b) = topFun a + topFun b := fun a b => by
    let S := a.val.coeff.support ∪ b.val.coeff.support
    have haS : a.val.coeff.support ⊆ S := Finset.subset_union_left
    have hbS : b.val.coeff.support ⊆ S := Finset.subset_union_right
    have habS : (a + b).val.coeff.support ⊆ S := by
      intro q hq
      have hmem : (a.val + b.val).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hmem
      by_cases ha0 : a.val.coeff q = 0
      · rw [ha0, zero_add] at hmem; exact hbS (Finsupp.mem_support_iff.mpr hmem)
      · exact haS (Finsupp.mem_support_iff.mpr ha0)
    dsimp only [topFun]
    rw [Finset.sum_subset habS (fun q _ hq => by
          have hz : (⟨(a + b).val.coeff q, (a + b).property q⟩ : PW.space q) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hq)
          rw [hz, map_zero]),
        Finset.sum_subset haS (fun q _ hq => by
          have hz : (⟨a.val.coeff q, a.property q⟩ : PW.space q) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hq)
          rw [hz, map_zero]),
        Finset.sum_subset hbS (fun q _ hq => by
          have hz : (⟨b.val.coeff q, b.property q⟩ : PW.space q) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hq)
          rw [hz, map_zero]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← map_add]
    congr 1
  have htop_incl : ∀ (q : ℤ) (p : PW.space q),
      topFun (PW.toIndexedAlgebra.incl q p) = onPiece q p := by
    intro q p
    have hsub : (PW.toIndexedAlgebra.incl q p).val.coeff.support ⊆ {q} := by
      intro k hk
      rw [Finset.mem_singleton]
      by_contra hkq
      apply Finsupp.mem_support_iff.mp hk
      change (AddMonoidAlgebra.single q p.val).coeff k = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkq]
    dsimp only [topFun]
    rw [Finset.sum_subset hsub (fun k _ hk => by
          have hz : (⟨(PW.toIndexedAlgebra.incl q p).val.coeff k,
              (PW.toIndexedAlgebra.incl q p).property k⟩ : PW.space k) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hk)
          rw [hz, map_zero]),
        Finset.sum_singleton]
    congr 1; apply Subtype.ext
    change (AddMonoidAlgebra.single q p.val).coeff q = p.val
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  let topRees : PW.rees →ₐ[K] Polynomial C :=
    { toFun := topFun
      map_zero' := by simp [topFun]
      map_one' := by rw [← PW.toIndexedAlgebra.incl_unit, htop_incl, honPiece_one]
      map_add' := htop_add
      map_mul' := fun a b => by
        induction a using PW.toIndexedAlgebra.induction with
        | zero => rw [zero_mul]; simp [topFun]
        | add a₁ a₂ ih₁ ih₂ => rw [add_mul, htop_add, ih₁, ih₂, ← add_mul, htop_add]
        | hom i p =>
          induction b using PW.toIndexedAlgebra.induction with
          | zero => rw [mul_zero]; simp [topFun]
          | add b₁ b₂ ih₁ ih₂ => rw [mul_add, htop_add, ih₁, ih₂, ← mul_add, htop_add]
          | hom j r =>
            rw [PW.toIndexedAlgebra.incl_mul, htop_incl, htop_incl, htop_incl]
            exact honPiece_mul i j p r
      commutes' := fun c => by
        have h1 : algebraMap K PW.rees c =
            PW.toIndexedAlgebra.incl 0 ⟨c • (1 : Polynomial R), (PW.space 0).smul_mem c PW.one⟩ := by
          rw [Algebra.algebraMap_eq_smul_one, ← PW.toIndexedAlgebra.incl_unit, ← map_smul]; rfl
        rw [h1, htop_incl, show (⟨c • (1 : Polynomial R), _⟩ : PW.space 0) = c • ⟨1, PW.one⟩ from rfl,
          map_smul, honPiece_one, Algebra.algebraMap_eq_smul_one] }
  have hshift_ker : ∀ a ∈ PW.shift, topRees a = 0 := fun a ha => by
    change ∑ q ∈ a.val.coeff.support, onPiece q ⟨a.val.coeff q, a.property q⟩ = 0
    refine Finset.sum_eq_zero fun q _ => Vertex.FRegular.polynomial_ext fun n => ?_
    rw [honPiece_coeff, Polynomial.coeff_zero]
    have h0 : W.term (q - (n : ℤ)) ⟨(a.val.coeff q).coeff n, a.property q n⟩ = 0 := by
      rw [W.term_zero_iff]
      have hmem : (a.val.coeff q).coeff n ∈ W.space (q - 1 - (n : ℤ)) := ha q n
      rwa [show q - 1 - (n : ℤ) = (q - (n : ℤ)) - 1 by omega] at hmem
    rw [h0, map_zero]
  let toPoly : PW.Gr →ₐ[K] Polynomial C := Ideal.Quotient.liftₐ PW.shift topRees hshift_ker
  have htoPoly_term : ∀ (q : ℤ) (p : PW.space q), toPoly (PW.term q p) = onPiece q p :=
    fun q p => htop_incl q p
  have hproj_toPoly : ∀ (a : PW.rees) (q : ℤ),
      (Adjoin.grading G).proj q (toPoly (PW.proj a)) =
        onPiece q (PW.toIndexedAlgebra.component q a) := by
    intro a q
    change (Adjoin.grading G).proj q (∑ k ∈ a.val.coeff.support, onPiece k ⟨a.val.coeff k, a.property k⟩) = _
    rw [map_sum]
    by_cases hq : q ∈ a.val.coeff.support
    · rw [Finset.sum_eq_single_of_mem q hq]
      · rw [(Adjoin.grading G).on_pure (honPiece_hom q _) q, ite_eq_left rfl]; rfl
      · intro k _ hkq
        rw [(Adjoin.grading G).on_pure (honPiece_hom k _) q, ite_eq_right (Ne.symm hkq)]
    · have hz : PW.toIndexedAlgebra.component q a = 0 :=
        Subtype.ext (Finsupp.notMem_support_iff.mp hq)
      rw [hz, map_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkq : q ≠ k := fun h => hq (h ▸ hk)
      rw [(Adjoin.grading G).on_pure (honPiece_hom k _) q, ite_eq_right hkq]
  have hbij : Function.Bijective toPoly := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := PW.proj_surjective z
      change Ideal.Quotient.mk PW.shift a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      intro q n
      have h0 : onPiece q (PW.toIndexedAlgebra.component q a) = 0 := by
        rw [← hproj_toPoly a q, hz, map_zero]
      have hn : (onPiece q (PW.toIndexedAlgebra.component q a)).coeff n = 0 := by
        rw [h0, Polynomial.coeff_zero]
      rw [honPiece_coeff] at hn
      have hterm0 : W.term (q - (n : ℤ)) ⟨(a.val.coeff q).coeff n, a.property q n⟩ = 0 :=
        E.equiv.symm.injective (hn.trans (map_zero E.equiv.symm).symm)
      have hmem := (W.term_zero_iff _).mp hterm0
      rwa [show q - (n : ℤ) - 1 = (q - 1) - (n : ℤ) by omega] at hmem
    · intro f
      induction f using Polynomial.induction_on with
      | C c =>
        have hhit : ∀ w : W.Gr, ∃ z : PW.Gr, toPoly z = Polynomial.C (E.equiv.symm w) := by
          intro w
          induction w using W.induction with
          | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
          | add w₁ w₂ ih₁ ih₂ =>
            obtain ⟨z₁, hz₁⟩ := ih₁
            obtain ⟨z₂, hz₂⟩ := ih₂
            exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, map_add, map_add]⟩
          | hom k x =>
            have hCx : Polynomial.C x.val ∈ PW.space k := fun n => by
              rw [Polynomial.coeff_C]
              by_cases hn : n = 0
              · subst hn; rw [ite_eq_left rfl, Nat.cast_zero, sub_zero]; exact x.property
              · rw [ite_eq_right hn]; exact (W.space _).zero_mem
            refine ⟨PW.term k ⟨Polynomial.C x.val, hCx⟩, Vertex.FRegular.polynomial_ext fun n => ?_⟩
            rw [htoPoly_term, honPiece_coeff]
            conv_rhs => rw [Polynomial.coeff_C]
            by_cases hn : n = 0
            · subst hn
              rw [ite_eq_left rfl]
              congr 1
              exact hterm_eq (by omega) (by rw [Polynomial.coeff_C, ite_eq_left rfl]) (hCx 0) x.property
            · rw [ite_eq_right hn]
              have hz : (⟨(Polynomial.C x.val).coeff n, hCx n⟩ : W.space (k - (n : ℤ))) = 0 :=
                Subtype.ext (by dsimp only; rw [Polynomial.coeff_C, ite_eq_right hn]; rfl)
              rw [hz, map_zero, map_zero]
        obtain ⟨z, hz⟩ := hhit (E.equiv c)
        exact ⟨z, by rwa [E.equiv.symm_apply_apply] at hz⟩
      | add f₁ f₂ ih₁ ih₂ =>
        obtain ⟨z₁, hz₁⟩ := ih₁
        obtain ⟨z₂, hz₂⟩ := ih₂
        exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
      | monomial n c ih =>
        obtain ⟨z₁, hz₁⟩ := ih
        have hX : (Polynomial.X : Polynomial R) ∈ PW.space 1 := fun m => by
          rw [Polynomial.coeff_X]
          by_cases hm : 1 = m
          · subst hm; rw [ite_eq_left rfl, Nat.cast_one, sub_self]; exact W.one
          · rw [ite_eq_right hm]; exact (W.space _).zero_mem
        have htoX : toPoly (PW.term 1 ⟨Polynomial.X, hX⟩) = Polynomial.X := by
          apply Vertex.FRegular.polynomial_ext; intro m
          rw [htoPoly_term, honPiece_coeff]
          conv_rhs => rw [Polynomial.coeff_X]
          by_cases hm : 1 = m
          · subst hm
            rw [ite_eq_left rfl]
            have h1 : W.term ((1 : ℤ) - ((1 : ℕ) : ℤ)) ⟨(Polynomial.X : Polynomial R).coeff 1, hX 1⟩ =
                W.term 0 ⟨1, W.one⟩ :=
              hterm_eq (by omega) (by rw [Polynomial.coeff_X, ite_eq_left rfl]) _ _
            rw [h1, W.term_one, map_one]
          · rw [ite_eq_right hm]
            have hz : (⟨(Polynomial.X : Polynomial R).coeff m, hX m⟩ : W.space ((1 : ℤ) - (m : ℤ))) = 0 :=
              Subtype.ext (by dsimp only; rw [Polynomial.coeff_X, ite_eq_right hm]; rfl)
            rw [hz, map_zero, map_zero]
        exact ⟨z₁ * PW.term 1 ⟨Polynomial.X, hX⟩, by rw [map_mul, hz₁, htoX, mul_assoc, ← pow_succ]⟩
  let e : PW.Gr ≃ₐ[K] Polynomial C := AlgEquiv.ofBijective toPoly hbij
  refine ⟨e.symm, hbot, fun q z => ?_⟩
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := PW.proj_surjective (e.symm z)
    refine ⟨PW.toIndexedAlgebra.component q a, e.injective ?_⟩
    rw [e.apply_symm_apply]
    change toPoly (PW.term q (PW.toIndexedAlgebra.component q a)) = z
    rw [htoPoly_term, ← hproj_toPoly a q, ha]
    change (Adjoin.grading G).proj q (e (e.symm z)) = z
    rw [e.apply_symm_apply, (Adjoin.grading G).fixed hq]
  · rintro ⟨p, hp⟩
    have hzp : z = onPiece q p := by
      have := congrArg e hp.symm
      rw [e.apply_symm_apply] at this
      exact this.trans (htoPoly_term q p)
    rw [hzp]
    exact honPiece_hom q p

/-- Increasing filtration on the height Rees algebra `W.rees` (`⨁_{m} W_m R z^m`) whose associated
graded algebra is `Polynomial C` with the doubled height grading on `C` and degree `1` on `X`. -/
def reesFiltration (W : Increasing K R) : Increasing K W.rees where
  space q :=
    { carrier := {a : W.rees | ∀ m : ℤ, a.val.coeff m ∈ W.space (q - m)}
      zero_mem' := fun m => by
        change (0 : AddMonoidAlgebra R ℤ).coeff m ∈ W.space (q - m)
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact (W.space _).zero_mem
      add_mem' := fun {a b} ha hb m => by
        change (a.val + b.val).coeff m ∈ W.space (q - m)
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact (W.space _).add_mem (ha m) (hb m)
      smul_mem' := fun c a ha m => by
        change (c • a.val).coeff m ∈ W.space (q - m)
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
        exact (W.space _).smul_mem c (ha m) }
  one := fun m => by
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : R)).coeff m ∈ W.space (0 - m)
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hm : m = 0
    · subst hm; rw [Finsupp.single_eq_same, sub_zero]; exact W.one
    · rw [Finsupp.single_eq_of_ne hm]; exact (W.space _).zero_mem
  mul := fun {i j a b} ha hb m => by
    change (a.val * b.val).coeff m ∈ W.space (i + j - m)
    exact IndexedAlgebra.mul_mem (fun k => W.space (i - k)) (fun k => W.space (j - k))
      (fun k => W.space (i + j - k))
      (fun {k l x y} hx hy => by
        rw [show i + j - (k + l) = (i - k) + (j - l) by omega]
        exact W.mul hx hy) ha hb m
  mono := fun {i j} hij a ha m => W.mono (by omega) (ha m)
  exhaustive := fun a => by
    let M : ℕ := a.val.coeff.support.sup (fun m => (2 * m).toNat)
    refine ⟨(M : ℤ), fun m => ?_⟩
    by_cases hm : m ∈ a.val.coeff.support
    · have hle : (2 * m).toNat ≤ M := Finset.le_sup (f := fun k => (2 * k).toNat) hm
      exact W.mono (by omega) (a.property m)
    · rw [Finsupp.notMem_support_iff.mp hm]
      exact (W.space _).zero_mem

/-- The associated graded algebra of `reesFiltration W` is canonically `Polynomial C` with grading
`Adjoin.piece H2`, where `H2` is the doubled grading of `H`. -/
def reesFiltration_comparison {H H2 : ℤ → C → Prop} {W : Increasing K R}
    (E : Transfer.Height K W H) (G2 : Regular.Grading (algebraMap K C) H2)
    (h2_even : ∀ (k : ℤ) (x : C), H2 (2 * k) x ↔ H k x) :
    Transfer.Height K (reesFiltration W) (Adjoin.piece H2) := by
  let RW := reesFiltration W
  have hbot : RW.space (-1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    ext m
    change a.val.coeff m = 0
    have hmem : a.val.coeff m ∈ W.space (-1) := by
      by_cases hm : m < 0
      · exact W.mono (by omega) (a.property m)
      · exact W.mono (by omega) (ha m)
    rw [E.bottom, Submodule.mem_bot] at hmem
    exact hmem
  have hterm_eq : ∀ {a b : ℤ} {x y : R} (hab : a = b) (hxy : x = y)
      (ha : x ∈ W.space a) (hb : y ∈ W.space b),
      W.term a ⟨x, ha⟩ = W.term b ⟨y, hb⟩ := fun hab hxy _ _ => by subst hab; subst hxy; rfl
  let coeffAt (q : ℤ) (a : RW.space q) (n : ℕ) : C :=
    if (q + (n : ℤ)) % 2 = 0 then
      E.equiv.symm (W.term (q - (q + (n : ℤ)) / 2)
        ⟨a.val.val.coeff ((q + (n : ℤ)) / 2), a.property _⟩)
    else 0
  let onPiece (q : ℤ) : RW.space q →ₗ[K] Polynomial C :=
    { toFun := fun a => AddMonoidAlgebra.ofCoeff
        (Finsupp.onFinset (a.val.val.coeff.support.image (fun m => (2 * m - q).toNat))
          (coeffAt q a) (fun n hn => by
            dsimp only [coeffAt] at hn
            by_cases heven : (q + (n : ℤ)) % 2 = 0
            · rw [ite_eq_left heven] at hn
              refine Finset.mem_image.mpr ⟨(q + (n : ℤ)) / 2, ?_, by omega⟩
              refine Finsupp.mem_support_iff.mpr fun h0 => hn ?_
              have hz : (⟨a.val.val.coeff ((q + (n : ℤ)) / 2), a.property _⟩ :
                  W.space (q - (q + (n : ℤ)) / 2)) = 0 := Subtype.ext h0
              rw [hz, map_zero, map_zero]
            · rw [ite_eq_right heven] at hn; exact (hn rfl).elim))
      map_add' := fun a₁ a₂ => Vertex.FRegular.polynomial_ext fun n => by
        change coeffAt q (a₁ + a₂) n = coeffAt q a₁ n + coeffAt q a₂ n
        dsimp only [coeffAt]
        by_cases heven : (q + (n : ℤ)) % 2 = 0
        · rw [ite_eq_left heven, ite_eq_left heven, ite_eq_left heven,
            ← map_add E.equiv.symm, ← map_add (W.term _)]
          congr 2
        · rw [ite_eq_right heven, ite_eq_right heven, ite_eq_right heven, add_zero]
      map_smul' := fun c a => Vertex.FRegular.polynomial_ext fun n => by
        change coeffAt q (c • a) n = c • coeffAt q a n
        dsimp only [coeffAt]
        by_cases heven : (q + (n : ℤ)) % 2 = 0
        · rw [ite_eq_left heven, ite_eq_left heven,
            ← map_smul E.equiv.symm, ← map_smul (W.term _)]
          congr 2
        · rw [ite_eq_right heven, ite_eq_right heven, smul_zero] }
  have honPiece_coeff : ∀ (q : ℤ) (a : RW.space q) (n : ℕ),
      (onPiece q a).coeff n = coeffAt q a n := fun _ _ _ => rfl
  have honPiece_hom : ∀ (q : ℤ) (a : RW.space q), Adjoin.piece H2 q (onPiece q a) := by
    intro q a n
    rw [honPiece_coeff]
    dsimp only [coeffAt]
    by_cases heven : (q + (n : ℤ)) % 2 = 0
    · rw [ite_eq_left heven, show q - (n : ℤ) = 2 * (q - (q + (n : ℤ)) / 2) by omega,
        h2_even, E.grade, E.equiv.apply_symm_apply]
      exact ⟨⟨a.val.val.coeff ((q + (n : ℤ)) / 2), a.property _⟩, rfl⟩
    · rw [ite_eq_right heven]
      exact (G2.part _).zero_mem
  have hincl_mem : ∀ (q m : ℤ) (x : W.space m) (hxq : x.val ∈ W.space (q - m)),
      W.toIndexedAlgebra.incl m x ∈ RW.space q := fun q m x hxq k => by
    change (AddMonoidAlgebra.single m x.val).coeff k ∈ W.space (q - k)
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hkm : k = m
    · subst hkm; rw [Finsupp.single_eq_same]; exact hxq
    · rw [Finsupp.single_eq_of_ne hkm]; exact (W.space _).zero_mem
  have honPiece_incl : ∀ (q m : ℤ) (x : W.space m) (hxq : x.val ∈ W.space (q - m)),
      onPiece q ⟨W.toIndexedAlgebra.incl m x, hincl_mem q m x hxq⟩ =
        if q ≤ 2 * m then
          Polynomial.C (E.equiv.symm (W.term (q - m) ⟨x.val, hxq⟩)) *
            Polynomial.X ^ (2 * m - q).toNat
        else 0 := by
    intro q m x hxq
    apply Vertex.FRegular.polynomial_ext; intro n
    rw [honPiece_coeff]
    dsimp only [coeffAt]
    by_cases hle : q ≤ 2 * m
    · rw [ite_eq_left hle, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      by_cases hneq : (2 * m - q).toNat = n
      · have hqn : q + (n : ℤ) = 2 * m := by omega
        have heven : (q + (n : ℤ)) % 2 = 0 := by omega
        have hdiv : (q + (n : ℤ)) / 2 = m := by omega
        rw [hneq, Finsupp.single_eq_same, ite_eq_left heven]
        congr 1
        have hval : (W.toIndexedAlgebra.incl m x).val.coeff ((q + (n : ℤ)) / 2) = x.val := by
          change (AddMonoidAlgebra.single m x.val).coeff ((q + (n : ℤ)) / 2) = x.val
          rw [hdiv, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        exact hterm_eq (by omega) hval _ hxq
      · rw [Finsupp.single_eq_of_ne (Ne.symm hneq)]
        by_cases heven : (q + (n : ℤ)) % 2 = 0
        · rw [ite_eq_left heven]
          have hne_m : (q + (n : ℤ)) / 2 ≠ m := by omega
          have hz : (⟨(W.toIndexedAlgebra.incl m x).val.coeff ((q + (n : ℤ)) / 2),
              hincl_mem q m x hxq _⟩ : W.space (q - (q + (n : ℤ)) / 2)) = 0 := Subtype.ext (by
            change (AddMonoidAlgebra.single m x.val).coeff ((q + (n : ℤ)) / 2) = 0
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne_m])
          rw [hz, map_zero, map_zero]
        · rw [ite_eq_right heven]
    · rw [ite_eq_right hle, Polynomial.coeff_zero]
      by_cases heven : (q + (n : ℤ)) % 2 = 0
      · rw [ite_eq_left heven]
        have hne_m : (q + (n : ℤ)) / 2 ≠ m := by omega
        have hz : (⟨(W.toIndexedAlgebra.incl m x).val.coeff ((q + (n : ℤ)) / 2),
            hincl_mem q m x hxq _⟩ : W.space (q - (q + (n : ℤ)) / 2)) = 0 := Subtype.ext (by
          change (AddMonoidAlgebra.single m x.val).coeff ((q + (n : ℤ)) / 2) = 0
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne_m])
        rw [hz, map_zero, map_zero]
      · rw [ite_eq_right heven]
  have hsum_eval : ∀ (S : Finset ℤ) (f : ℤ → ℤ →₀ R) (k : ℤ),
      (∑ m ∈ S, f m) k = ∑ m ∈ S, f m k := fun S f k => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  have hdecomp : ∀ (q : ℤ) (a : RW.space q),
      a = ∑ m ∈ a.val.val.coeff.support,
        ⟨W.toIndexedAlgebra.incl m ⟨a.val.val.coeff m, a.val.property m⟩,
          hincl_mem q m ⟨a.val.val.coeff m, a.val.property m⟩ (a.property m)⟩ := by
    intro q a
    apply Subtype.ext; apply Subtype.ext; apply AddMonoidAlgebra.ext; ext k
    rw [Submodule.coe_sum]
    change a.val.val.coeff k =
      (W.toIndexedAlgebra.sums.val (∑ m ∈ a.val.val.coeff.support,
        W.toIndexedAlgebra.incl m ⟨a.val.val.coeff m, a.val.property m⟩)).coeff k
    rw [map_sum, AddMonoidAlgebra.coeff_sum, hsum_eval]
    by_cases hk : k ∈ a.val.val.coeff.support
    · rw [Finset.sum_eq_single_of_mem k hk]
      · change a.val.val.coeff k = (AddMonoidAlgebra.single k (a.val.val.coeff k)).coeff k
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro m _ hmk
        change (AddMonoidAlgebra.single m (a.val.val.coeff m)).coeff k = 0
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hmk)]
    · rw [Finsupp.notMem_support_iff.mp hk]
      symm; refine Finset.sum_eq_zero fun m hm => ?_
      have hkm : k ≠ m := fun h => hk (h ▸ hm)
      change (AddMonoidAlgebra.single m (a.val.val.coeff m)).coeff k = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkm]
  have honPiece_mul_single : ∀ (i j m₁ m₂ : ℤ) (x : W.space m₁) (y : W.space m₂)
      (hxi : x.val ∈ W.space (i - m₁)) (hyj : y.val ∈ W.space (j - m₂)),
      onPiece (i + j) ⟨W.toIndexedAlgebra.incl m₁ x * W.toIndexedAlgebra.incl m₂ y,
          RW.mul (hincl_mem i m₁ x hxi) (hincl_mem j m₂ y hyj)⟩ =
        onPiece i ⟨W.toIndexedAlgebra.incl m₁ x, hincl_mem i m₁ x hxi⟩ *
          onPiece j ⟨W.toIndexedAlgebra.incl m₂ y, hincl_mem j m₂ y hyj⟩ := by
    intro i j m₁ m₂ x y hxi hyj
    have hxy_ij : x.val * y.val ∈ W.space (i + j - (m₁ + m₂)) := by
      rw [show i + j - (m₁ + m₂) = (i - m₁) + (j - m₂) by omega]
      exact W.mul hxi hyj
    have heq_sub : (⟨W.toIndexedAlgebra.incl m₁ x * W.toIndexedAlgebra.incl m₂ y,
        RW.mul (hincl_mem i m₁ x hxi) (hincl_mem j m₂ y hyj)⟩ : RW.space (i + j)) =
        ⟨W.toIndexedAlgebra.incl (m₁ + m₂) ⟨x.val * y.val, W.mul x.property y.property⟩,
          hincl_mem (i + j) (m₁ + m₂) ⟨x.val * y.val, W.mul x.property y.property⟩ hxy_ij⟩ :=
      Subtype.ext (W.toIndexedAlgebra.incl_mul x y)
    rw [heq_sub, honPiece_incl (i + j) (m₁ + m₂) _ hxy_ij,
      honPiece_incl i m₁ x hxi, honPiece_incl j m₂ y hyj]
    by_cases h1 : i ≤ 2 * m₁
    · by_cases h2 : j ≤ 2 * m₂
      · have h12 : i + j ≤ 2 * (m₁ + m₂) := by omega
        rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2,
          mul_mul_mul_comm, ← map_mul Polynomial.C, ← map_mul E.equiv.symm, W.term_mul, ← pow_add]
        have hexp : (2 * m₁ - i).toNat + (2 * m₂ - j).toNat = (2 * (m₁ + m₂) - (i + j)).toNat := by
          omega
        rw [hexp]
        congr 3
        exact hterm_eq (by omega) rfl hxy_ij (W.mul hxi hyj)
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
        by_cases h12 : i + j ≤ 2 * (m₁ + m₂)
        · rw [ite_eq_left h12]
          have h0 : W.term (i + j - (m₁ + m₂)) ⟨x.val * y.val, hxy_ij⟩ = 0 := by
            rw [W.term_zero_iff]
            exact W.mono (by omega) (W.mul hxi y.property)
          rw [h0, map_zero, map_zero, zero_mul]
        · rw [ite_eq_right h12]
    · rw [ite_eq_right h1, zero_mul]
      by_cases h12 : i + j ≤ 2 * (m₁ + m₂)
      · rw [ite_eq_left h12]
        have h0 : W.term (i + j - (m₁ + m₂)) ⟨x.val * y.val, hxy_ij⟩ = 0 := by
          rw [W.term_zero_iff]
          exact W.mono (by omega) (W.mul x.property hyj)
        rw [h0, map_zero, map_zero, zero_mul]
      · rw [ite_eq_right h12]
  have honPiece_mul : ∀ (i j : ℤ) (a : RW.space i) (b : RW.space j),
      onPiece (i + j) ⟨a.val * b.val, RW.mul a.property b.property⟩ =
        onPiece i a * onPiece j b := by
    intro i j a b
    have hab : (⟨a.val * b.val, RW.mul a.property b.property⟩ : RW.space (i + j)) =
        ∑ m₁ ∈ a.val.val.coeff.support, ∑ m₂ ∈ b.val.val.coeff.support,
          ⟨W.toIndexedAlgebra.incl m₁ ⟨a.val.val.coeff m₁, a.val.property m₁⟩ *
            W.toIndexedAlgebra.incl m₂ ⟨b.val.val.coeff m₂, b.val.property m₂⟩,
            RW.mul (hincl_mem i m₁ ⟨a.val.val.coeff m₁, a.val.property m₁⟩ (a.property m₁))
              (hincl_mem j m₂ ⟨b.val.val.coeff m₂, b.val.property m₂⟩ (b.property m₂))⟩ := by
      apply Subtype.ext
      change a.val * b.val = _
      have ha_val := congrArg Subtype.val (hdecomp i a)
      have hb_val := congrArg Subtype.val (hdecomp j b)
      rw [Submodule.coe_sum] at ha_val hb_val
      conv_lhs => rw [ha_val, hb_val, Finset.sum_mul]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum, Submodule.coe_sum]
    rw [hab, map_sum]
    conv_rhs => rw [hdecomp i a, hdecomp j b, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ =>
      honPiece_mul_single i j m₁ m₂ _ _ (a.property m₁) (b.property m₂)
  have honPiece_one : onPiece 0 ⟨1, RW.one⟩ = 1 := by
    have h1 : (⟨1, RW.one⟩ : RW.space 0) =
        ⟨W.toIndexedAlgebra.incl 0 ⟨1, W.one⟩, hincl_mem 0 0 ⟨1, W.one⟩ (by simpa using W.one)⟩ :=
      Subtype.ext W.toIndexedAlgebra.incl_unit.symm
    rw [h1, honPiece_incl 0 0 ⟨1, W.one⟩ (by simpa using W.one), ite_eq_left (by omega)]
    have ht : W.term ((0 : ℤ) - 0) ⟨1, by simpa using W.one⟩ = W.term 0 ⟨1, W.one⟩ :=
      hterm_eq (by omega) rfl _ _
    rw [ht, W.term_one, map_one, map_one, show (2 * (0 : ℤ) - 0).toNat = 0 by rfl, pow_zero, mul_one]
  let topFun (a : RW.rees) : Polynomial C :=
    ∑ q ∈ a.val.coeff.support, onPiece q ⟨a.val.coeff q, a.property q⟩
  have htop_add : ∀ a b : RW.rees, topFun (a + b) = topFun a + topFun b := fun a b => by
    let S := a.val.coeff.support ∪ b.val.coeff.support
    have haS : a.val.coeff.support ⊆ S := Finset.subset_union_left
    have hbS : b.val.coeff.support ⊆ S := Finset.subset_union_right
    have habS : (a + b).val.coeff.support ⊆ S := by
      intro q hq
      have hmem : (a.val + b.val).coeff q ≠ 0 := Finsupp.mem_support_iff.mp hq
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hmem
      by_cases ha0 : a.val.coeff q = 0
      · rw [ha0, zero_add] at hmem; exact hbS (Finsupp.mem_support_iff.mpr hmem)
      · exact haS (Finsupp.mem_support_iff.mpr ha0)
    dsimp only [topFun]
    rw [Finset.sum_subset habS (fun q _ hq => by
          have hz : (⟨(a + b).val.coeff q, (a + b).property q⟩ : RW.space q) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hq)
          rw [hz, map_zero]),
        Finset.sum_subset haS (fun q _ hq => by
          have hz : (⟨a.val.coeff q, a.property q⟩ : RW.space q) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hq)
          rw [hz, map_zero]),
        Finset.sum_subset hbS (fun q _ hq => by
          have hz : (⟨b.val.coeff q, b.property q⟩ : RW.space q) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hq)
          rw [hz, map_zero]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← map_add]
    congr 1
  have htop_incl : ∀ (q : ℤ) (a : RW.space q),
      topFun (RW.toIndexedAlgebra.incl q a) = onPiece q a := by
    intro q a
    have hsub : (RW.toIndexedAlgebra.incl q a).val.coeff.support ⊆ {q} := by
      intro k hk
      rw [Finset.mem_singleton]
      by_contra hkq
      apply Finsupp.mem_support_iff.mp hk
      change (AddMonoidAlgebra.single q a.val).coeff k = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkq]
    dsimp only [topFun]
    rw [Finset.sum_subset hsub (fun k _ hk => by
          have hz : (⟨(RW.toIndexedAlgebra.incl q a).val.coeff k,
              (RW.toIndexedAlgebra.incl q a).property k⟩ : RW.space k) = 0 :=
            Subtype.ext (Finsupp.notMem_support_iff.mp hk)
          rw [hz, map_zero]),
        Finset.sum_singleton]
    congr 1; apply Subtype.ext
    change (AddMonoidAlgebra.single q a.val).coeff q = a.val
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  let topRees : RW.rees →ₐ[K] Polynomial C :=
    { toFun := topFun
      map_zero' := by simp [topFun]
      map_one' := by rw [← RW.toIndexedAlgebra.incl_unit, htop_incl, honPiece_one]
      map_add' := htop_add
      map_mul' := fun a b => by
        induction a using RW.toIndexedAlgebra.induction with
        | zero => rw [zero_mul]; simp [topFun]
        | add a₁ a₂ ih₁ ih₂ => rw [add_mul, htop_add, ih₁, ih₂, ← add_mul, htop_add]
        | hom i x =>
          induction b using RW.toIndexedAlgebra.induction with
          | zero => rw [mul_zero]; simp [topFun]
          | add b₁ b₂ ih₁ ih₂ => rw [mul_add, htop_add, ih₁, ih₂, ← mul_add, htop_add]
          | hom j y =>
            rw [RW.toIndexedAlgebra.incl_mul, htop_incl, htop_incl, htop_incl]
            exact honPiece_mul i j x y
      commutes' := fun c => by
        have h1 : algebraMap K RW.rees c =
            RW.toIndexedAlgebra.incl 0 ⟨c • (1 : W.rees), (RW.space 0).smul_mem c RW.one⟩ := by
          rw [Algebra.algebraMap_eq_smul_one, ← RW.toIndexedAlgebra.incl_unit, ← map_smul]; rfl
        rw [h1, htop_incl, show (⟨c • (1 : W.rees), _⟩ : RW.space 0) = c • ⟨1, RW.one⟩ from rfl,
          map_smul, honPiece_one, Algebra.algebraMap_eq_smul_one] }
  have hshift_ker : ∀ a ∈ RW.shift, topRees a = 0 := fun a ha => by
    change ∑ q ∈ a.val.coeff.support, onPiece q ⟨a.val.coeff q, a.property q⟩ = 0
    refine Finset.sum_eq_zero fun q _ => Vertex.FRegular.polynomial_ext fun n => ?_
    rw [honPiece_coeff, Polynomial.coeff_zero]
    dsimp only [coeffAt]
    by_cases heven : (q + (n : ℤ)) % 2 = 0
    · rw [ite_eq_left heven]
      have h0 : W.term (q - (q + (n : ℤ)) / 2)
          ⟨(a.val.coeff q).val.coeff ((q + (n : ℤ)) / 2), a.property q _⟩ = 0 := by
        rw [W.term_zero_iff]
        have hmem := ha q ((q + (n : ℤ)) / 2)
        rwa [show q - 1 - (q + (n : ℤ)) / 2 = q - (q + (n : ℤ)) / 2 - 1 by omega] at hmem
      rw [h0, map_zero]
    · rw [ite_eq_right heven]
  let toPoly : RW.Gr →ₐ[K] Polynomial C := Ideal.Quotient.liftₐ RW.shift topRees hshift_ker
  have htoPoly_term : ∀ (q : ℤ) (a : RW.space q), toPoly (RW.term q a) = onPiece q a :=
    fun q a => htop_incl q a
  have hproj_toPoly : ∀ (a : RW.rees) (q : ℤ),
      (Adjoin.grading G2).proj q (toPoly (RW.proj a)) =
        onPiece q (RW.toIndexedAlgebra.component q a) := by
    intro a q
    change (Adjoin.grading G2).proj q (∑ k ∈ a.val.coeff.support, onPiece k ⟨a.val.coeff k, a.property k⟩) = _
    rw [map_sum]
    by_cases hq : q ∈ a.val.coeff.support
    · rw [Finset.sum_eq_single_of_mem q hq]
      · rw [(Adjoin.grading G2).on_pure (honPiece_hom q _) q, ite_eq_left rfl]; rfl
      · intro k _ hkq
        rw [(Adjoin.grading G2).on_pure (honPiece_hom k _) q, ite_eq_right (Ne.symm hkq)]
    · have hz : RW.toIndexedAlgebra.component q a = 0 :=
        Subtype.ext (Finsupp.notMem_support_iff.mp hq)
      rw [hz, map_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkq : q ≠ k := fun h => hq (h ▸ hk)
      rw [(Adjoin.grading G2).on_pure (honPiece_hom k _) q, ite_eq_right hkq]
  have hbij : Function.Bijective toPoly := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := RW.proj_surjective z
      change Ideal.Quotient.mk RW.shift a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      intro q m
      by_cases h2m : 2 * m < q
      · exact W.mono (by omega) ((a.val.coeff q).property m)
      · let n : ℕ := (2 * m - q).toNat
        have hqn : q + (n : ℤ) = 2 * m := by omega
        have heven : (q + (n : ℤ)) % 2 = 0 := by omega
        have hdiv : (q + (n : ℤ)) / 2 = m := by omega
        have h0 : onPiece q (RW.toIndexedAlgebra.component q a) = 0 := by
          rw [← hproj_toPoly a q, hz, map_zero]
        have hn : (onPiece q (RW.toIndexedAlgebra.component q a)).coeff n = 0 := by
          rw [h0, Polynomial.coeff_zero]
        rw [honPiece_coeff] at hn
        dsimp only [coeffAt] at hn
        rw [ite_eq_left heven] at hn
        have hterm0 : W.term (q - (q + (n : ℤ)) / 2)
            ⟨(a.val.coeff q).val.coeff ((q + (n : ℤ)) / 2), a.property q _⟩ = 0 :=
          E.equiv.symm.injective (hn.trans (map_zero E.equiv.symm).symm)
        have hmem := (W.term_zero_iff _).mp hterm0
        rw [hdiv] at hmem
        rwa [show q - m - 1 = q - 1 - m by omega] at hmem
    · intro f
      induction f using Polynomial.induction_on with
      | C c =>
        have hhit : ∀ w : W.Gr, ∃ z : RW.Gr, toPoly z = Polynomial.C (E.equiv.symm w) := by
          intro w
          induction w using W.induction with
          | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
          | add w₁ w₂ ih₁ ih₂ =>
            obtain ⟨z₁, hz₁⟩ := ih₁
            obtain ⟨z₂, hz₂⟩ := ih₂
            exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂, map_add, map_add]⟩
          | hom k x =>
            have hxk : x.val ∈ W.space (2 * k - k) := by
              rw [show 2 * k - k = k by omega]; exact x.property
            refine ⟨RW.term (2 * k) ⟨W.toIndexedAlgebra.incl k x, hincl_mem (2 * k) k x hxk⟩, ?_⟩
            rw [htoPoly_term, honPiece_incl (2 * k) k x hxk, ite_eq_left (by omega),
              show (2 * k - 2 * k).toNat = 0 by omega, pow_zero, mul_one]
            congr 2
            exact hterm_eq (by omega) rfl hxk x.property
        obtain ⟨z, hz⟩ := hhit (E.equiv c)
        exact ⟨z, by rwa [E.equiv.symm_apply_apply] at hz⟩
      | add f₁ f₂ ih₁ ih₂ =>
        obtain ⟨z₁, hz₁⟩ := ih₁
        obtain ⟨z₂, hz₂⟩ := ih₂
        exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩
      | monomial n c ih =>
        obtain ⟨z₁, hz₁⟩ := ih
        have h1_mem1 : (1 : R) ∈ W.space 1 := W.mono (by omega : (0 : ℤ) ≤ 1) W.one
        have h1_mem0 : (1 : R) ∈ W.space ((1 : ℤ) - 1) := by simpa using W.one
        let zRees : RW.space 1 :=
          ⟨W.toIndexedAlgebra.incl 1 ⟨1, h1_mem1⟩, hincl_mem 1 1 ⟨1, h1_mem1⟩ h1_mem0⟩
        have htoX : toPoly (RW.term 1 zRees) = Polynomial.X := by
          rw [htoPoly_term, honPiece_incl 1 1 ⟨1, h1_mem1⟩ h1_mem0, ite_eq_left (by omega)]
          have ht : W.term ((1 : ℤ) - 1) ⟨1, h1_mem0⟩ = W.term 0 ⟨1, W.one⟩ :=
            hterm_eq (by omega) rfl _ _
          rw [ht, W.term_one, map_one, map_one, one_mul,
            show (2 * (1 : ℤ) - 1).toNat = 1 by rfl, pow_one]
        exact ⟨z₁ * RW.term 1 zRees, by rw [map_mul, hz₁, htoX, mul_assoc, ← pow_succ]⟩
  let e : RW.Gr ≃ₐ[K] Polynomial C := AlgEquiv.ofBijective toPoly hbij
  refine ⟨e.symm, hbot, fun q z => ?_⟩
  constructor
  · intro hq
    obtain ⟨a, ha⟩ := RW.proj_surjective (e.symm z)
    refine ⟨RW.toIndexedAlgebra.component q a, e.injective ?_⟩
    rw [e.apply_symm_apply]
    change toPoly (RW.term q (RW.toIndexedAlgebra.component q a)) = z
    rw [htoPoly_term, ← hproj_toPoly a q, ha]
    change (Adjoin.grading G2).proj q (e (e.symm z)) = z
    rw [e.apply_symm_apply, (Adjoin.grading G2).fixed hq]
  · rintro ⟨a, ha⟩
    have hza : z = onPiece q a := by
      have := congrArg e ha.symm
      rw [e.apply_symm_apply] at this
      exact this.trans (htoPoly_term q a)
    rw [hza]
    exact honPiece_hom q a

end GeneralFiltrationTransfer

section FilteredTransfer

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} (d : F.Data) (J : Finset F.P)

/-! #### Polynomial extension `Polynomial (cartanFace d J)` -/

theorem cartanFace_poly_dim (red : G.Reductive) (hJ : OppositionStable d J) :
    ringKrullDim (Polynomial (cartanFace d J)) = ↑(D_J d J + 1) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨m, σ, B, hσ, hB, w, r, g, P, hw⟩ :=
    Free.bounded_presentation (faceHeightGrading d J) (faceHeight_connected d J red)
      (cartanFace_height_boundedPairing d J red hJ)
  obtain ⟨b, _, _⟩ := hw
  have hcard : Fintype.card σ = D_J d J := by
    have h1 := P.dimension b
    rw [cartanFace_dim d J red hJ] at h1
    exact_mod_cast h1.symm
  have Q := Adjoin.presentation (faceHeightGrading d J) P
  have hdim := Q.dimension (b, ⟨0, P.pos⟩)
  rw [Fintype.card_option, hcard] at hdim
  exact hdim

theorem cartanFace_poly_strong (red : G.Reductive) (hJ : OppositionStable d J) :
    FRegular.Strong (Polynomial (cartanFace d J)) := by
  let : CharP (cartanFace d J) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (cartanFace d J)) 2 (by decide)
  obtain ⟨f, hf, _, _⟩ := cartanFace_exhaustive J red hJ
  exact hf.polynomial

theorem cartanFace_poly_stronglyFRegular (red : G.Reductive) (hJ : OppositionStable d J) :
    StronglyFRegular (Polynomial (cartanFace d J)) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact StronglyFRegular.of_affine K (cartanFace_poly_strong d J red hJ)

theorem cartanFace_poly_normal (red : G.Reductive) (hJ : OppositionStable d J) :
    IsIntegrallyClosed (Polynomial (cartanFace d J)) := by
  let := cartanFace_domain d red (J := J)
  let : CharP (Polynomial (cartanFace d J)) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (Polynomial (cartanFace d J))) 2 (by decide)
  exact FamilyFields.strong_isIntegrallyClosed (cartanFace_poly_strong d J red hJ)

theorem cartanFace_poly_residuePairing (red : G.Reductive) (hJ : OppositionStable d J) :
    Free.ResiduePairing K (Adjoin.piece (faceHeightPart d J)) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨m, σ, B, hσ, hB, w, r, g, P, hw⟩ :=
    Free.bounded_presentation (faceHeightGrading d J) (faceHeight_connected d J red)
      (cartanFace_height_boundedPairing d J red hJ)
  exact (Adjoin.presentation (faceHeightGrading d J) P).change_grading
    (Adjoin.grading (faceHeightGrading d J))
    (Adjoin.grading (faceHeightGrading d J))
    (Adjoin.shifts_symm P.pos hw)
    (Adjoin.connected (faceHeightGrading d J) (faceHeight_connected d J red))
    (Adjoin.no_constant (faceHeightGrading d J)
      (fun q x hq hx => by rw [(faceHeightGrading d J).on_pure hx 0, ite_eq_right (by omega)])
      P.pos P.parameter)

theorem cartanFace_poly_double_residuePairing (red : G.Reductive) (hJ : OppositionStable d J) :
    Free.ResiduePairing K (Adjoin.piece (faceDoubleHeightPart d J)) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  obtain ⟨m, σ, B, hσ, hB, w, r, g, P, hw⟩ :=
    Free.bounded_presentation (faceHeightGrading d J) (faceHeight_connected d J red)
      (cartanFace_height_boundedPairing d J red hJ)
  exact (Adjoin.presentation (faceHeightGrading d J) P).change_grading
    (Adjoin.grading (faceHeightGrading d J))
    (Adjoin.grading (faceDoubleHeightGrading d J))
    (Adjoin.shifts_symm P.pos hw)
    (Adjoin.connected (faceDoubleHeightGrading d J) (faceDoubleHeight_connected d J red))
    (Adjoin.no_constant (faceDoubleHeightGrading d J)
      (fun q x hq hx => by
        have hx2 : faceDoubleHeightPart d J (2 * q) x := fun i hi =>
          hx i (by change 2 * d.height i.val ≠ 2 * q at hi; omega)
        rw [(faceDoubleHeightGrading d J).on_pure hx2 0, ite_eq_right (by omega)])
      P.pos P.parameter)

theorem cartanFace_poly_gorenstein (red : G.Reductive) (hJ : OppositionStable d J) :
    Gorenstein (Polynomial (cartanFace d J)) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact (gradedFiltration_comparison (Adjoin.grading (faceHeightGrading d J))).gorenstein_from_residue
    (Adjoin.grading (faceHeightGrading d J))
    (Adjoin.connected (faceHeightGrading d J) (faceHeight_connected d J red))
    (cartanFace_poly_residuePairing d J red hJ)

/-! #### Filtered transfer to any `R` with `gr_W R ≃ cartanFace d J`, `Polynomial R`, and `W.rees` -/

section FilteredRing

variable {R : Type} [CommRing R] [Algebra K R] {W : Increasing K R}

theorem filtered_face_domain (red : G.Reductive)
    (E : Transfer.Height K W (faceHeightPart d J)) : IsDomain R := by
  let := cartanFace_domain d red (J := J)
  exact Transfer.Associated.domain E.equiv E.bottom

theorem filtered_face_finiteType (red : G.Reductive) (hJ : J ⊆ d.roots)
    (E : Transfer.Height K W (faceHeightPart d J)) : Algebra.FiniteType K R := by
  let := cartanFace_domain d red (J := J)
  let := cartanFace_finiteType d red hJ
  exact finiteType_of_height E (faceHeightGrading d J) (faceHeight_connected d J red)

theorem filtered_face_dim (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) :
    ringKrullDim R = ↑(D_J d J) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact (E.dimension (faceHeightGrading d J) (faceHeight_connected d J red)).trans
    (cartanFace_dim d J red hJ)

theorem filtered_face_gorenstein (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : Gorenstein R := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact E.gorenstein_from_residue (faceHeightGrading d J)
    (faceHeight_connected d J red) (cartanFace_height_residuePairing d J red hJ)

theorem filtered_face_strong (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : FRegular.Strong R := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact E.strong (faceHeightGrading d J) (faceHeight_connected d J red)
    (cartanFace_height_residuePairing d J red hJ) (cartanFace_strong d red hJroot)

theorem filtered_face_stronglyFRegular (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : StronglyFRegular R := by
  let := filtered_face_domain d J red E
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := filtered_face_finiteType d J red hJroot E
  exact StronglyFRegular.of_affine K (filtered_face_strong d J red hJ E)

theorem filtered_face_normal (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : IsIntegrallyClosed R := by
  let := filtered_face_domain d J red E
  let : CharP R 2 := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  exact FamilyFields.strong_isIntegrallyClosed (filtered_face_strong d J red hJ E)

-- Polynomial extension `Polynomial R`

theorem filtered_poly_domain (red : G.Reductive)
    (E : Transfer.Height K W (faceHeightPart d J)) : IsDomain (Polynomial R) := by
  let := filtered_face_domain d J red E
  infer_instance

theorem filtered_poly_finiteType (red : G.Reductive) (hJ : J ⊆ d.roots)
    (E : Transfer.Height K W (faceHeightPart d J)) : Algebra.FiniteType K (Polynomial R) := by
  let := filtered_face_finiteType d J red hJ E
  infer_instance

theorem filtered_poly_dim (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) :
    ringKrullDim (Polynomial R) = ↑(D_J d J + 1) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact ((polyFiltration_comparison E (faceHeightGrading d J)).dimension
      (Adjoin.grading (faceHeightGrading d J))
      (Adjoin.connected (faceHeightGrading d J) (faceHeight_connected d J red))).trans
    (cartanFace_poly_dim d J red hJ)

theorem filtered_poly_gorenstein (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : Gorenstein (Polynomial R) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact (polyFiltration_comparison E (faceHeightGrading d J)).gorenstein_from_residue
    (Adjoin.grading (faceHeightGrading d J))
    (Adjoin.connected (faceHeightGrading d J) (faceHeight_connected d J red))
    (cartanFace_poly_residuePairing d J red hJ)

theorem filtered_poly_strong (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : FRegular.Strong (Polynomial R) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact (polyFiltration_comparison E (faceHeightGrading d J)).strong
    (Adjoin.grading (faceHeightGrading d J))
    (Adjoin.connected (faceHeightGrading d J) (faceHeight_connected d J red))
    (cartanFace_poly_residuePairing d J red hJ)
    (cartanFace_poly_strong d J red hJ)

theorem filtered_poly_stronglyFRegular (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : StronglyFRegular (Polynomial R) := by
  let := filtered_poly_domain d J red E
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := filtered_poly_finiteType d J red hJroot E
  exact StronglyFRegular.of_affine K (filtered_poly_strong d J red hJ E)

theorem filtered_poly_normal (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : IsIntegrallyClosed (Polynomial R) := by
  let := filtered_poly_domain d J red E
  let : CharP (Polynomial R) 2 :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (Polynomial R)) 2 (by decide)
  exact FamilyFields.strong_isIntegrallyClosed (filtered_poly_strong d J red hJ E)

-- Positive height Rees algebra `W.rees` (`⨁_{m ≥ 0} W_m R z^m`)

private def reesComparison (E : Transfer.Height K W (faceHeightPart d J)) :
    Transfer.Height K (reesFiltration W) (Adjoin.piece (faceDoubleHeightPart d J)) :=
  reesFiltration_comparison E (faceDoubleHeightGrading d J) (fun k x => by
    constructor
    · intro h i hi; exact h i (by change 2 * d.height i.val ≠ 2 * k; omega)
    · intro h i hi; exact h i (by change 2 * d.height i.val ≠ 2 * k at hi; omega))

theorem filtered_rees_domain (red : G.Reductive)
    (E : Transfer.Height K W (faceHeightPart d J)) : IsDomain W.rees := by
  let := cartanFace_domain d red (J := J)
  exact Transfer.Associated.domain (reesComparison d J E).equiv (reesComparison d J E).bottom

theorem filtered_rees_finiteType (red : G.Reductive) (hJ : J ⊆ d.roots)
    (E : Transfer.Height K W (faceHeightPart d J)) : Algebra.FiniteType K W.rees := by
  let := cartanFace_domain d red (J := J)
  let := cartanFace_finiteType d red hJ
  exact finiteType_of_height (reesComparison d J E)
    (Adjoin.grading (faceDoubleHeightGrading d J))
    (Adjoin.connected (faceDoubleHeightGrading d J) (faceDoubleHeight_connected d J red))

theorem filtered_rees_dim (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) :
    ringKrullDim W.rees = ↑(D_J d J + 1) := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact ((reesComparison d J E).dimension
      (Adjoin.grading (faceDoubleHeightGrading d J))
      (Adjoin.connected (faceDoubleHeightGrading d J) (faceDoubleHeight_connected d J red))).trans
    (cartanFace_poly_dim d J red hJ)

theorem filtered_rees_gorenstein (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : Gorenstein W.rees := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact (reesComparison d J E).gorenstein_from_residue
    (Adjoin.grading (faceDoubleHeightGrading d J))
    (Adjoin.connected (faceDoubleHeightGrading d J) (faceDoubleHeight_connected d J red))
    (cartanFace_poly_double_residuePairing d J red hJ)

theorem filtered_rees_strong (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : FRegular.Strong W.rees := by
  let := cartanFace_domain d red (J := J)
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := cartanFace_finiteType d red hJroot
  exact (reesComparison d J E).strong
    (Adjoin.grading (faceDoubleHeightGrading d J))
    (Adjoin.connected (faceDoubleHeightGrading d J) (faceDoubleHeight_connected d J red))
    (cartanFace_poly_double_residuePairing d J red hJ)
    (cartanFace_poly_strong d J red hJ)

theorem filtered_rees_stronglyFRegular (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : StronglyFRegular W.rees := by
  let := filtered_rees_domain d J red E
  have hJroot : J ⊆ d.roots := hJ.1.trans fun _ ha => (mem_simpleRoots.mp ha).1
  let := filtered_rees_finiteType d J red hJroot E
  exact StronglyFRegular.of_affine K (filtered_rees_strong d J red hJ E)

theorem filtered_rees_normal (red : G.Reductive) (hJ : OppositionStable d J)
    (E : Transfer.Height K W (faceHeightPart d J)) : IsIntegrallyClosed W.rees := by
  let := filtered_rees_domain d J red E
  let : CharP W.rees 2 := CharP.of_ringHom_of_ne_zero (algebraMap K W.rees) 2 (by decide)
  exact FamilyFields.strong_isIntegrallyClosed (filtered_rees_strong d J red hJ E)

end FilteredRing

/-! #### Special-case degree canonical module corollaries (`J = ∅` and `J = simpleRoots d.roots`) -/

/-- For `J = ∅`, the degree canonical shift is unconditionally `-d.D` (`eq:rho`). -/
theorem cartanFace_empty_degree_canonical (red : G.Reductive) :
    ∃ e : Canonical.Omega (faceDegreeGrading d ∅).indexed d.D d.D,
      Canonical.Generates e := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  have hinv : d.InvolutiveLongest := (hsp.longestRepresentative rank.central).involutive
  have ⟨_, _, _, _, hD, hdeg⟩ := face_empty hsp.support p.expansion hinv
  have hopp : OppositionStable d ∅ :=
    ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hcan := cartanFace_degree_canonical d ∅ red hopp (by rw [hD, hdeg])
  rwa [hD, hdeg] at hcan

/-- For `J = simpleRoots d.roots`, the degree canonical shift is unconditionally `0`. -/
theorem cartanFace_full_degree_canonical (red : G.Reductive) :
    ∃ e : Canonical.Omega (faceDegreeGrading d (simpleRoots d.roots)).indexed 0 0,
      Canonical.Generates e := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.ordinary red hr
  have hsp : p.parameters.RootSpaces := rank.ordinary_spaces red hr
  have hinv : d.InvolutiveLongest := (hsp.longestRepresentative rank.central).involutive
  have ⟨hopp, _, _, _, hD, hδ, _⟩ := face_full hsp.support p.expansion hinv
  have hdeg : d.degree (deltaFace d (simpleRoots d.roots)) = 0 := by
    rw [hδ]; exact d.degree_zero
  have hcan := cartanFace_degree_canonical d (simpleRoots d.roots) red hopp (by rw [hD, hdeg]; omega)
  rwa [hD, hdeg] at hcan

end FilteredTransfer

end
end CharTwo.Extension.FaceCartan

#print axioms CharTwo.Extension.FaceCartan.faceProj_comp_faceIncl
#print axioms CharTwo.Extension.FaceCartan.mem_ker_faceProj
#print axioms CharTwo.Extension.FaceCartan.faceAction_exists
#print axioms CharTwo.Extension.FaceCartan.cartanFace_domain
#print axioms CharTwo.Extension.FaceCartan.cartanFace_finiteType
#print axioms CharTwo.Extension.FaceCartan.cartanFace_strong
#print axioms CharTwo.Extension.FaceCartan.cartanFace_stronglyFRegular
#print axioms CharTwo.Extension.FaceCartan.cartanFace_normal
#print axioms CharTwo.Extension.FaceCartan.cartanFace_upper
#print axioms CharTwo.Extension.FaceCartan.cartanFace_exhaustive
#print axioms CharTwo.Extension.FaceCartan.cartanFace_dim
#print axioms CharTwo.Extension.FaceCartan.cartanFace_height_pairing
#print axioms CharTwo.Extension.FaceCartan.cartanFace_degree_pairing
#print axioms CharTwo.Extension.FaceCartan.cartanFace_gorenstein
#print axioms CharTwo.Extension.FaceCartan.cartanFace_height_canonical
#print axioms CharTwo.Extension.FaceCartan.cartanFace_degree_canonical
#print axioms CharTwo.Extension.FaceCartan.cartanFace_empty_degree_canonical
#print axioms CharTwo.Extension.FaceCartan.cartanFace_full_degree_canonical
#print axioms CharTwo.Extension.FaceCartan.cartanFace_poly_dim
#print axioms CharTwo.Extension.FaceCartan.cartanFace_poly_gorenstein
#print axioms CharTwo.Extension.FaceCartan.cartanFace_poly_strong
#print axioms CharTwo.Extension.FaceCartan.cartanFace_poly_stronglyFRegular
#print axioms CharTwo.Extension.FaceCartan.cartanFace_poly_normal
#print axioms CharTwo.Extension.FaceCartan.filtered_face_domain
#print axioms CharTwo.Extension.FaceCartan.filtered_face_finiteType
#print axioms CharTwo.Extension.FaceCartan.filtered_face_dim
#print axioms CharTwo.Extension.FaceCartan.filtered_face_gorenstein
#print axioms CharTwo.Extension.FaceCartan.filtered_face_strong
#print axioms CharTwo.Extension.FaceCartan.filtered_face_stronglyFRegular
#print axioms CharTwo.Extension.FaceCartan.filtered_face_normal
#print axioms CharTwo.Extension.FaceCartan.filtered_poly_domain
#print axioms CharTwo.Extension.FaceCartan.filtered_poly_finiteType
#print axioms CharTwo.Extension.FaceCartan.filtered_poly_dim
#print axioms CharTwo.Extension.FaceCartan.filtered_poly_gorenstein
#print axioms CharTwo.Extension.FaceCartan.filtered_poly_strong
#print axioms CharTwo.Extension.FaceCartan.filtered_poly_stronglyFRegular
#print axioms CharTwo.Extension.FaceCartan.filtered_poly_normal
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_domain
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_finiteType
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_dim
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_gorenstein
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_strong
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_stronglyFRegular
#print axioms CharTwo.Extension.FaceCartan.filtered_rees_normal
