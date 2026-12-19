import CharTwo.ExampleGL2Reductive
import CharTwo.GroupFunctorHom
import CharTwo.SymbolPGLGeneralLinear
import CharTwo.SymbolParityScheme

/-!
# Canonical homomorphisms SL₂ × G_m → GL₂ → PGL₂ and their scheme kernels

Constructs `G_m`, `SL₂ × G_m`, the central isogeny `SL₂ × G_m → GL₂` with
scheme kernel `μ₂^diag` on every commutative `K`-algebra, and the central
quotient `GL₂ → PGL₂` (reusing `PGL2.fromGL`) with scheme kernel `G_m`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup Algebra.TensorProduct
open scoped TensorProduct

namespace Gm
variable (K : Type) [Field K]

def functor : GroupFunctor K where
  obj R _ _ := Rˣ
  group _ _ _ := inferInstance
  map u := Units.map u.toRingHom.toMonoidHom
  id _ _ _ _ := Units.ext rfl
  comp _ _ _ := Units.ext rfl

abbrev Poly := MvPolynomial (Fin 2) K
def relation : Poly K := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
def ideal : Ideal (Poly K) := Ideal.span {relation K}
abbrev Coord := Poly K ⧸ ideal K
abbrev quotient : Poly K →ₐ[K] Coord K := Ideal.Quotient.mkₐ K (ideal K)
def t : Coord K := quotient K (MvPolynomial.X 0)
def tInv : Coord K := quotient K (MvPolynomial.X 1)

theorem mul_inv : t K * tInv K = 1 := by
  have h : quotient K (relation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [relation, map_sub, map_mul, map_one] at h
  exact sub_eq_zero.mp h

theorem finite_type : Algebra.FiniteType K (Coord K) :=
  Algebra.FiniteType.of_surjective (quotient K) (Ideal.Quotient.mkₐ_surjective _ _)

variable {R : Type} [CommRing R] [Algebra K R]

def evaluate (z : Rˣ) : Coord K →ₐ[K] R := by
  let f := MvPolynomial.aeval (R := K) ![z.val, (z⁻¹ : Rˣ).val]
  have h : ideal K ≤ RingHom.ker f.toRingHom := by
    rw [ideal, Ideal.span_singleton_le_iff_mem]
    change f (relation K) = 0
    simp only [relation, map_sub, map_mul, map_one, f, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Units.mul_inv, sub_self]
  exact Ideal.Quotient.liftₐ (ideal K) f (fun _ ha => h ha)

theorem eval_t (z : Rˣ) : evaluate K z (t K) = z.val :=
  MvPolynomial.aeval_X (R := K) _ 0

theorem eval_tInv (z : Rˣ) : evaluate K z (tInv K) = (z⁻¹ : Rˣ).val :=
  MvPolynomial.aeval_X (R := K) _ 1

theorem hom_ext {p q : Coord K →ₐ[K] R} (h0 : p (t K) = q (t K)) (h1 : p (tInv K) = q (tInv K)) :
    p = q := by
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

def chart (R : Type) [CommRing R] [Algebra K R] : (Coord K →ₐ[K] R) ≃ Rˣ where
  toFun p := ⟨p (t K), p (tInv K), by rw [← map_mul, mul_inv, map_one],
    by rw [← map_mul, mul_comm, mul_inv, map_one]⟩
  invFun := evaluate K
  left_inv p := hom_ext K (eval_t K _) (eval_tInv K _)
  right_inv z := Units.ext (eval_t K z)

def coordinates : (functor K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := Units.ext rfl

abbrev group := (coordinates K).groupScheme
def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* Rˣ :=
  (coordinates K).points R

theorem points_t (x : (group K).Point R) : (points K R x).val = x.eval (t K) := rfl

end Gm

namespace SL2Gm
variable (K : Type) [Field K]

def functor : GroupFunctor K where
  obj R _ _ := SL2.Mat R × Rˣ
  group _ _ _ := inferInstance
  map u := MonoidHom.prodMap (Matrix.SpecialLinearGroup.map u.toRingHom)
    (Units.map u.toRingHom.toMonoidHom)
  id _ _ _ _ := Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl) (Units.ext rfl)
  comp _ _ _ := Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl) (Units.ext rfl)

abbrev Coord := SL2.Coord K ⊗[K] Gm.Coord K

theorem finite_type : Algebra.FiniteType K (Coord K) := by
  let p : MvPolynomial (SL2.Index ⊕ Fin 2) K →ₐ[K] Coord K :=
    MvPolynomial.aeval (Sum.elim (fun i => SL2.entry K i.1 i.2 ⊗ₜ[K] (1 : Gm.Coord K))
      (fun j => (1 : SL2.Coord K) ⊗ₜ[K] Gm.quotient K (MvPolynomial.X j)))
  apply Algebra.FiniteType.of_surjective p
  intro z
  change z ∈ p.range
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact p.range.add_mem hx hy
  | tmul a b =>
    have ha : a ⊗ₜ[K] (1 : Gm.Coord K) ∈ p.range := by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (SL2.ideal K) a
      induction f using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        exact p.range.algebraMap_mem r
      | add f g hf hg => rw [map_add, TensorProduct.add_tmul]; exact p.range.add_mem hf hg
      | mul_X f i hf =>
        rw [map_mul]
        have hmul : (SL2.quotient K f * SL2.quotient K (MvPolynomial.X i)) ⊗ₜ[K] (1 : Gm.Coord K) =
            (SL2.quotient K f ⊗ₜ[K] (1 : Gm.Coord K)) *
              (SL2.entry K i.1 i.2 ⊗ₜ[K] (1 : Gm.Coord K)) := by
          rw [tmul_mul_tmul, mul_one]; rfl
        rw [hmul]
        exact p.range.mul_mem hf ⟨MvPolynomial.X (Sum.inl i), MvPolynomial.aeval_X _ _⟩
    have hb : (1 : SL2.Coord K) ⊗ₜ[K] b ∈ p.range := by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Gm.ideal K) b
      induction g using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        change (includeRight (R := K) (A := SL2.Coord K) (B := Gm.Coord K))
          (algebraMap K (Gm.Coord K) r) ∈ p.range
        rw [AlgHom.commutes]
        exact p.range.algebraMap_mem r
      | add f g hf hg => rw [map_add, TensorProduct.tmul_add]; exact p.range.add_mem hf hg
      | mul_X f j hf =>
        rw [map_mul]
        have hmul : (1 : SL2.Coord K) ⊗ₜ[K] (Gm.quotient K f * Gm.quotient K (MvPolynomial.X j)) =
            ((1 : SL2.Coord K) ⊗ₜ[K] Gm.quotient K f) *
              ((1 : SL2.Coord K) ⊗ₜ[K] Gm.quotient K (MvPolynomial.X j)) := by
          rw [tmul_mul_tmul, mul_one]
        rw [hmul]
        exact p.range.mul_mem hf ⟨MvPolynomial.X (Sum.inr j), MvPolynomial.aeval_X _ _⟩
    have hprod : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : Gm.Coord K)) * ((1 : SL2.Coord K) ⊗ₜ[K] b) := by
      rw [tmul_mul_tmul, mul_one, one_mul]
    rw [hprod]
    exact p.range.mul_mem ha hb

variable {R : Type} [CommRing R] [Algebra K R]

def chart (R : Type) [CommRing R] [Algebra K R] :
    (Coord K →ₐ[K] R) ≃ (SL2.Mat R × Rˣ) where
  toFun p := (SL2.chart K R (p.comp includeLeft), Gm.chart K R (p.comp includeRight))
  invFun x := Algebra.TensorProduct.lift (SL2.evaluate K x.1) (Gm.evaluate K x.2)
    (fun _ _ => Commute.all _ _)
  left_inv p := by
    apply Algebra.TensorProduct.ext'
    intro a b
    have hl : SL2.evaluate K (SL2.chart K R (p.comp includeLeft)) = p.comp includeLeft :=
      (SL2.chart K R).left_inv (p.comp includeLeft)
    have hr : Gm.evaluate K (Gm.chart K R (p.comp includeRight)) = p.comp includeRight :=
      (Gm.chart K R).left_inv (p.comp includeRight)
    change SL2.evaluate K (SL2.chart K R (p.comp includeLeft)) a *
      Gm.evaluate K (Gm.chart K R (p.comp includeRight)) b = p (a ⊗ₜ[K] b)
    rw [hl, hr]
    change p (a ⊗ₜ[K] 1) * p (1 ⊗ₜ[K] b) = p (a ⊗ₜ[K] b)
    rw [← map_mul, tmul_mul_tmul, mul_one, one_mul]
  right_inv x := Prod.ext
    (by
      dsimp only
      have h : (Algebra.TensorProduct.lift (SL2.evaluate K x.1) (Gm.evaluate K x.2)
          (fun _ _ => Commute.all _ _)).comp includeLeft = SL2.evaluate K x.1 := by
        ext a; simp
      rw [h]; exact (SL2.chart K R).right_inv x.1)
    (by
      dsimp only
      have h : (Algebra.TensorProduct.lift (SL2.evaluate K x.1) (Gm.evaluate K x.2)
          (fun _ _ => Commute.all _ _)).comp includeRight = Gm.evaluate K x.2 := by
        ext b; simp
      rw [h]; exact (Gm.chart K R).right_inv x.2)

def coordinates : (functor K).Coordinates (Coord K) where
  chart := chart K
  natural _ _ := Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun _ _ => rfl) (Units.ext rfl)

abbrev group := (coordinates K).groupScheme
def points (R : Type) [CommRing R] [Algebra K R] : (group K).Point R ≃* (SL2.Mat R × Rˣ) :=
  (coordinates K).points R

end SL2Gm

variable (K : Type) [Field K]

/-- Inclusion `SL₂ → GL₂`. -/
def toSLFun : (SL2.matrices K).Hom (functor K) where
  app _ _ _ := Matrix.SpecialLinearGroup.toGL
  natural _ _ := Units.ext (Matrix.ext fun _ _ => rfl)

def toSL : (SL2.group K).Hom (group K) :=
  (SL2.coordinates K).induced (coordinates K) (toSLFun K)

theorem toSL_point {R : Type} [CommRing R] [Algebra K R] (x : (SL2.group K).Point R) :
    points K R ((toSL K).point x) = Matrix.SpecialLinearGroup.toGL (SL2.points K R x) :=
  (SL2.coordinates K).induced_point (coordinates K) (toSLFun K) x

/-- Central inclusion `G_m → GL₂` as scalar matrices. -/
def centerGmFun : (Gm.functor K).Hom (functor K) where
  app R _ _ := Matrix.GeneralLinearGroup.scalar (Fin 2)
  natural u z := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change u (Matrix.scalar (Fin 2) z.val i j) = Matrix.scalar (Fin 2) (u z.val) i j
    rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split <;> simp

def centerGm : (Gm.group K).Hom (group K) :=
  (Gm.coordinates K).induced (coordinates K) (centerGmFun K)

theorem centerGm_point {R : Type} [CommRing R] [Algebra K R] (x : (Gm.group K).Point R) :
    points K R ((centerGm K).point x) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Gm.points K R x) :=
  (Gm.coordinates K).induced_point (coordinates K) (centerGmFun K) x

/-- First projection `SL₂ × G_m → SL₂` and canonical inclusions. -/
def prSLFun : (SL2Gm.functor K).Hom (SL2.matrices K) where
  app _ _ _ := MonoidHom.fst _ _
  natural _ _ := rfl

def prSL : (SL2Gm.group K).Hom (SL2.group K) :=
  (SL2Gm.coordinates K).induced (SL2.coordinates K) (prSLFun K)

theorem prSL_point {R : Type} [CommRing R] [Algebra K R] (x : (SL2Gm.group K).Point R) :
    SL2.points K R ((prSL K).point x) = (SL2Gm.points K R x).1 :=
  (SL2Gm.coordinates K).induced_point (SL2.coordinates K) (prSLFun K) x

def inSLFun : (SL2.matrices K).Hom (SL2Gm.functor K) where
  app R _ _ := MonoidHom.inl (SL2.Mat R) Rˣ
  natural u _ := Prod.ext rfl (Units.ext (map_one u))

def inSL : (SL2.group K).Hom (SL2Gm.group K) :=
  (SL2.coordinates K).induced (SL2Gm.coordinates K) (inSLFun K)

theorem inSL_point {R : Type} [CommRing R] [Algebra K R] (x : (SL2.group K).Point R) :
    SL2Gm.points K R ((inSL K).point x) = (SL2.points K R x, 1) :=
  (SL2.coordinates K).induced_point (SL2Gm.coordinates K) (inSLFun K) x

/-- Central isogeny `SL₂ × G_m → GL₂`, `(g, z) ↦ z • g`. -/
def isogenyApp (R : Type) [CommRing R] : (SL2.Mat R × Rˣ) →* Mat R where
  toFun p := Matrix.GeneralLinearGroup.scalar (Fin 2) p.2 * Matrix.SpecialLinearGroup.toGL p.1
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    have hcomm : Commute (Matrix.SpecialLinearGroup.toGL p.1)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) q.2) := by
      apply Units.ext
      change p.1.val * Matrix.scalar (Fin 2) q.2.val = Matrix.scalar (Fin 2) q.2.val * p.1.val
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, mul_comm]
    calc
      Matrix.GeneralLinearGroup.scalar (Fin 2) p.2 *
          Matrix.GeneralLinearGroup.scalar (Fin 2) q.2 *
          (Matrix.SpecialLinearGroup.toGL p.1 * Matrix.SpecialLinearGroup.toGL q.1)
          = Matrix.GeneralLinearGroup.scalar (Fin 2) p.2 *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) q.2 *
              Matrix.SpecialLinearGroup.toGL p.1) * Matrix.SpecialLinearGroup.toGL q.1 := by
        simp only [mul_assoc]
      _ = Matrix.GeneralLinearGroup.scalar (Fin 2) p.2 *
            (Matrix.SpecialLinearGroup.toGL p.1 *
              Matrix.GeneralLinearGroup.scalar (Fin 2) q.2) *
            Matrix.SpecialLinearGroup.toGL q.1 := by rw [hcomm.symm.eq]
      _ = _ := by simp only [mul_assoc]

def isogenyFun : (SL2Gm.functor K).Hom (functor K) where
  app R _ _ := isogenyApp R
  natural u p := by
    change Matrix.GeneralLinearGroup.map u.toRingHom
        (Matrix.GeneralLinearGroup.scalar (Fin 2) p.2 * Matrix.SpecialLinearGroup.toGL p.1) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map u.toRingHom.toMonoidHom p.2) *
        Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map u.toRingHom p.1)
    rw [map_mul]
    congr 1
    · exact centerGmFun K |>.natural u p.2
    · exact toSLFun K |>.natural u p.1

def isogeny : (SL2Gm.group K).Hom (group K) :=
  (SL2Gm.coordinates K).induced (coordinates K) (isogenyFun K)

theorem isogeny_point {R : Type} [CommRing R] [Algebra K R] (x : (SL2Gm.group K).Point R) :
    points K R ((isogeny K).point x) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (SL2Gm.points K R x).2 *
        Matrix.SpecialLinearGroup.toGL (SL2Gm.points K R x).1 :=
  (SL2Gm.coordinates K).induced_point (coordinates K) (isogenyFun K) x

theorem isogeny_comp_inSL : (isogeny K).comp (inSL K) = toSL K := by
  apply AffineGroup.Hom.generic_ext
  apply (points K _).injective
  change points K _ ((isogeny K).point ((inSL K).point (SL2.group K).generic)) = _
  rw [isogeny_point, inSL_point, toSL_point]
  simp

/-- Diagonal `μ₂ ↪ SL₂ × G_m`, `w ↦ (w • I, w)`. -/
def scalarSL {R : Type} [CommRing R] (w : rootsOfUnity 2 R) : SL2.Mat R :=
  SL2.matrix w.val 0 0 w.val (by
    rw [zero_mul, sub_zero, ← pow_two]
    exact (mem_rootsOfUnity' 2 w.val).mp w.property)

def diagMuTwoApp (R : Type) [CommRing R] : rootsOfUnity 2 R →* (SL2.Mat R × Rˣ) where
  toFun w := (scalarSL w, w.val)
  map_one' := Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> rfl) rfl
  map_mul' w₁ w₂ := Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    change (scalarSL (w₁ * w₂)) i j = (scalarSL w₁ * scalarSL w₂) i j
    rw [SL2.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [scalarSL, SL2.matrix]) rfl

def diagMuTwoFun : (MuTwo.functor K).Hom (SL2Gm.functor K) where
  app R _ _ := diagMuTwoApp R
  natural u w := Prod.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    change u ((scalarSL w) i j) = (scalarSL (restrictRootsOfUnity u 2 w)) i j
    fin_cases i <;> fin_cases j <;> simp [scalarSL, SL2.matrix] <;> rfl) (Units.ext rfl)

def diagMuTwo : (MuTwo.group K).Hom (SL2Gm.group K) :=
  (MuTwo.coordinates K).induced (SL2Gm.coordinates K) (diagMuTwoFun K)

theorem diagMuTwo_point {R : Type} [CommRing R] [Algebra K R] (w : (MuTwo.group K).Point R) :
    SL2Gm.points K R ((diagMuTwo K).point w) =
      (scalarSL (MuTwo.points K R w), (MuTwo.points K R w).val) :=
  (MuTwo.coordinates K).induced_point (SL2Gm.coordinates K) (diagMuTwoFun K) w

/-- On every commutative `K`-algebra `R` (including nonreduced ones), the scheme kernel of
`SL₂ × G_m → GL₂` is exactly `μ₂^diag`. -/
theorem isogeny_kernel {R : Type} [CommRing R] [Algebra K R] (x : (SL2Gm.group K).Point R) :
    (isogeny K).point x = 1 ↔
      ∃ w : rootsOfUnity 2 R, SL2Gm.points K R x = (scalarSL w, w.val) := by
  rw [← (points K R).map_eq_one_iff, isogeny_point]
  set p := SL2Gm.points K R x
  constructor
  · intro h
    have hinv : Matrix.SpecialLinearGroup.toGL p.1 =
        Matrix.GeneralLinearGroup.scalar (Fin 2) p.2⁻¹ := by
      have := congrArg (Matrix.GeneralLinearGroup.scalar (Fin 2) p.2⁻¹ * ·) h
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, mul_one] at this
      exact this
    have hdet := congrArg Matrix.GeneralLinearGroup.det hinv
    rw [show Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL p.1) = 1 from
      Units.ext p.1.prop, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
    have hsq : p.2 ^ 2 = 1 := by
      have := congrArg (· * p.2 ^ 2) hdet
      rw [one_mul, inv_pow, inv_mul_cancel] at this
      exact this
    have hsq_val : (p.2 : R) ^ 2 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
    let w : rootsOfUnity 2 R := ⟨p.2, (mem_rootsOfUnity 2 p.2).mpr hsq⟩
    have hw_inv : p.2⁻¹ = p.2 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_two]
      exact hsq
    refine ⟨w, Prod.ext ?_ rfl⟩
    rw [hw_inv] at hinv
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hij := congrArg (fun M : Mat R => M.val i j) hinv
    change p.1.val i j = Matrix.scalar (Fin 2) p.2.val i j at hij
    rw [hij]
    fin_cases i <;> fin_cases j <;> simp [scalarSL, SL2.matrix, Matrix.scalar_apply, w]
  · rintro ⟨w, hp⟩
    rw [hp]
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [mul_apply]
    have hsq : (w.val : R) ^ 2 = 1 := (mem_rootsOfUnity' 2 w.val).mp w.property
    fin_cases i <;> fin_cases j <;>
      simp [scalarSL, SL2.matrix, Matrix.scalar_apply, ← pow_two, hsq]

theorem isogeny_kernel_eq_range {R : Type} [CommRing R] [Algebra K R] :
    ((isogeny K).point (R := R)).ker = ((diagMuTwo K).point (R := R)).range := by
  ext x
  rw [MonoidHom.mem_ker, isogeny_kernel, MonoidHom.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(MuTwo.points K R).symm w, (SL2Gm.points K R).injective ?_⟩
    rw [diagMuTwo_point, MulEquiv.apply_symm_apply, hw]
  · rintro ⟨y, rfl⟩
    exact ⟨MuTwo.points K R y, diagMuTwo_point K y⟩

variable [CharP K 2]

/-- The central quotient `GL₂ → PGL₂`, representing `PGL2.fromGL`. -/
theorem toPGL_exists :
    ∃! f : (group K).Hom (PGL2.group K), ∀ (R : Type) [CommRing R] [Algebra K R]
      (x : (group K).Point R), f.point x = PGL2.fromGL K R (points K R x) := by
  refine AffineGroup.Hom.represent_natural
    (fun R _ _ => (PGL2.fromGL K R).comp (points K R).toMonoidHom) ?_
  intro R S _ _ _ _ u x
  change Point.extend u (PGL2.fromGL K R (points K R x)) =
    PGL2.fromGL K S (points K S (Point.extend u x))
  rw [PGL2.fromGL_natural]
  exact congrArg (PGL2.fromGL K S) ((coordinates K).points_natural u x).symm

def toPGL : (group K).Hom (PGL2.group K) := (toPGL_exists K).choose

theorem toPGL_point {R : Type} [CommRing R] [Algebra K R] (x : (group K).Point R) :
    (toPGL K).point x = PGL2.fromGL K R (points K R x) :=
  (toPGL_exists K).choose_spec.1 R x

/-- On every commutative `K`-algebra `R`, the scheme kernel of `GL₂ → PGL₂` is `G_m(R)`. -/
theorem toPGL_kernel {R : Type} [CommRing R] [Algebra K R] (x : (group K).Point R) :
    (toPGL K).point x = 1 ↔ ∃ z : Rˣ, points K R x = Matrix.GeneralLinearGroup.scalar (Fin 2) z := by
  rw [toPGL_point, PGL2.fromGL_kernel]

theorem toPGL_kernel_eq_range {R : Type} [CommRing R] [Algebra K R] :
    ((toPGL K).point (R := R)).ker = ((centerGm K).point (R := R)).range := by
  ext x
  rw [MonoidHom.mem_ker, toPGL_kernel, MonoidHom.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(Gm.points K R).symm z, (points K R).injective ?_⟩
    rw [centerGm_point, MulEquiv.apply_symm_apply, hz]
  · rintro ⟨y, rfl⟩
    exact ⟨Gm.points K R y, centerGm_point K y⟩

theorem toPGL_comp_toSL : (toPGL K).comp (toSL K) = PGL2.projection K := by
  apply AffineGroup.Hom.generic_ext
  change (toPGL K).point ((toSL K).point (SL2.group K).generic) = _
  rw [toPGL_point, toSL_point, PGL2.fromGL_SL]

theorem toPGL_comp_isogeny :
    (toPGL K).comp (isogeny K) = (PGL2.projection K).comp (prSL K) := by
  apply AffineGroup.Hom.generic_ext
  change (toPGL K).point ((isogeny K).point (SL2Gm.group K).generic) =
    (PGL2.projection K).point ((prSL K).point (SL2Gm.group K).generic)
  rw [toPGL_point, isogeny_point, map_mul, PGL2.fromGL_scalar, one_mul, ← prSL_point,
    PGL2.fromGL_SL]

end
end CharTwo.GL2
