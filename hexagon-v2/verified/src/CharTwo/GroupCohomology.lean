import CharTwo.FirstGroup
import CharTwo.Distribution
import CharTwo.Bar
import CharTwo.Inversion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The two algebras of the manuscript

For the first Frobenius kernel we use the normalized bar complex on the
augmentation ideal of the dual of its coordinate algebra. The ring operation
comes from concatenation on cochains. On the group side we use the fixed
subring modulo the additive norms, with its actual representative filtration.
The maps below are constructed functorially from group homomorphisms.
-/
namespace CharTwo.AffineGroup
open CharTwo.Symbol
noncomputable section
set_option autoImplicit false

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] (G : AffineGroup K A)

/-- Inversion Tate algebra and its representative filtration. -/
abbrev T := Tate G.σ.toRingHom

abbrev F : ℕ → Ideal G.T := Symbol.F G.σ.toRingHom G.m

abbrev GrT := Gr G.F

abbrev Involutions := Inversion.Locus G.σ

theorem T_finiteType [Algebra.FiniteType K A] : Algebra.FiniteType K G.T :=
  Inversion.tate_finiteType G.σ G.involutive

theorem F_mul (p q : ℕ) : G.F p * G.F q ≤ G.F (p + q) :=
  Symbol.F_mul _ _ _ _

namespace Hom
variable {G} {H : AffineGroup K B} {L : AffineGroup K C}

@[ext] theorem ext {u v : G.Hom H} (h : u.pull = v.pull) : u = v := by
  cases u
  cases v
  congr

def pullT (f : G.Hom H) : H.T →ₐ[K] G.T where
  toRingHom := mapTate f.pull.toRingHom f.inv
  commutes' c := by
    change mapTate f.pull.toRingHom f.inv (algebraMap K H.T c) = algebraMap K G.T c
    rw [tate_algebraMap, tate_algebraMap, mapTate_cls]
    apply congrArg (cls _)
    exact Subtype.ext (f.pull.commutes c)

theorem pullT_mem (f : G.Hom H) {x : H.T} {q : ℕ} (hx : x ∈ H.F q) :
    f.pullT x ∈ G.F q :=
  mapTate_mem_F f.pull.toRingHom f.inv (fun _ h => f.m_le h) hx

@[simp] theorem pullT_id : (id G).pullT = AlgHom.id K G.T := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := cls_surjective _ x
  rfl

theorem pullT_comp (g : H.Hom L) (f : G.Hom H) :
    (g.comp f).pullT = f.pullT.comp g.pullT := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := cls_surjective _ x
  rfl

end Hom

variable [CharP K 2]

/-- Distribution algebra of `G₁`. -/
abbrev Dist := G.firstGroup.Dual

abbrev aug : G.Dist →ₐ[K] K := Dual.augmentation G.firstGroup

abbrev Aug := Bar.augmentationIdeal G.aug

theorem finite_dist [Algebra.FiniteType K A] : Module.Finite K G.Dist := by
  let := G.finite_first
  exact Module.Finite.of_injective (Dual.equiv G.firstGroup).toLinearMap
    (Dual.equiv G.firstGroup).injective

/-- The full normalized bar cohomology ring of `G₁` with its cup product. -/
abbrev H := Bar.augmented G.aug

abbrev Hq : ℕ → Submodule K G.H := Bar.degree K G.Aug

theorem Hq_independent : iSupIndep G.Hq := Bar.degree_independent _ _

theorem Hq_exhaustive : (⨆ n, G.Hq n) = ⊤ := Bar.degree_exhaustive _ _

theorem Hq_mul {p q : ℕ} {x y : G.H} (hx : x ∈ G.Hq p) (hy : y ∈ G.Hq q) :
    x * y ∈ G.Hq (p + q) := Bar.mul_mem_degree hx hy

abbrev evalT : G.T →ₐ[K] G.Involutions := Inversion.eval G.σ

theorem evalT_ker : RingHom.ker G.evalT = nilradical G.T :=
  Inversion.ker_eval G.σ G.involutive

theorem evalT_finite [Algebra.FiniteType K A] : RingHom.Finite G.evalT.toRingHom :=
  Inversion.eval_finite G.σ G.involutive

theorem evalT_squares (b : G.Involutions) : ∃ x, G.evalT x = b ^ 2 :=
  Inversion.square_in_range G.σ G.involutive b

namespace Hom
variable {G} {H : AffineGroup K B} {L : AffineGroup K C}

@[simp] theorem first_id : (id G).first = id G.firstGroup := by
  apply ext
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := G.π_surjective a
  rfl

theorem first_comp (g : H.Hom L) (f : G.Hom H) : (g.comp f).first = g.first.comp f.first := by
  apply ext
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := L.π_surjective a
  rfl

def pullBar (f : G.Hom H) :
    Bar.augmented (Dual.augmentation H) →ₐ[K] Bar.augmented (Dual.augmentation G) :=
  Bar.augmentedMap f.dual f.dual_aug

/-- Restriction in the cohomology of first kernels. -/
def pullH (f : G.Hom H) : H.H →ₐ[K] G.H :=
  f.first.pullBar

theorem pullH_mem (f : G.Hom H) {x : H.H} {q : ℕ} (hx : x ∈ H.Hq q) :
    f.pullH x ∈ G.Hq q := Bar.map_mem_degree _ hx

@[simp] theorem pullH_id : (id G).pullH = AlgHom.id K G.H := by
  unfold pullH
  rw [first_id]
  exact Bar.map_id

theorem pullH_comp (g : H.Hom L) (f : G.Hom H) :
    (g.comp f).pullH = f.pullH.comp g.pullH := by
  unfold pullH
  rw [first_comp]
  exact Bar.map_comp (Bar.augmentationMap f.first.dual f.first.dual_aug)
    (Bar.augmentationMap g.first.dual g.first.dual_aug)

end Hom

variable {G}

omit [CharP K 2] in
theorem conjugate_id : conjugate (1 : G.Point K) = Hom.id G :=
  Hom.ext conjugate_one

omit [CharP K 2] in
theorem conjugate_comp (g h : G.Point K) :
    conjugate (g * h) = (conjugate h).comp (conjugate g) :=
  Hom.ext (conjugate_mul _ _)

/-- Conjugation on the cup algebra. -/
def actH (g : G.Point K) : G.H →ₐ[K] G.H := (conjugate g).pullH

/-- Conjugation on the Tate algebra. -/
def actT (g : G.Point K) : G.T →ₐ[K] G.T := (conjugate g).pullT

@[simp] theorem actH_one : actH (1 : G.Point K) = AlgHom.id K G.H := by
  rw [actH, conjugate_id, Hom.pullH_id]

omit [CharP K 2] in
@[simp] theorem actT_one : actT (1 : G.Point K) = AlgHom.id K G.T := by
  rw [actT, conjugate_id, Hom.pullT_id]

theorem actH_mul (g h : G.Point K) :
    actH (g * h) = (actH g).comp (actH h) := by
  rw [actH, conjugate_comp, Hom.pullH_comp]
  rfl

omit [CharP K 2] in
theorem actT_mul (g h : G.Point K) :
    actT (g * h) = (actT g).comp (actT h) := by
  rw [actT, conjugate_comp, Hom.pullT_comp]
  rfl

theorem actH_graded (g : G.Point K) {q : ℕ} {x : G.H} (hx : x ∈ G.Hq q) :
    actH g x ∈ G.Hq q := (conjugate g).pullH_mem hx

omit [CharP K 2] in
theorem actT_filtered (g : G.Point K) {q : ℕ} {x : G.T} (hx : x ∈ G.F q) :
    actT g x ∈ G.F q := (conjugate g).pullT_mem hx

end
end CharTwo.AffineGroup
