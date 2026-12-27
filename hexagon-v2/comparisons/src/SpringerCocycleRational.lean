import SpringerCocycleLimit
import CharTwo.FiberDescent
import CharTwo.SymbolSchemeOpposite
import CharTwo.SymbolSchemeProduct

/-!
# Rationality of the primitive on the big cell

Scheme uniqueness, including on nonreduced rings, yields descent in the
fraction field itself. Ground point uniqueness would allow inseparability.
-/
noncomputable section
namespace SpringerCocycle
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol Algebra.TensorProduct
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open scoped Classical TensorProduct nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]

/-- A dominant monomorphism of affines has a rational inverse on functions.
The algebra B can have torsion or zero divisors. -/
theorem denominator [IsDomain A] (f : A →ₐ[K] B) (hi : Function.Injective f)
    (hm : ∀ {R : Type} [CommRing R] [Algebra K R] (p q : B →ₐ[K] R),
      p.comp f = q.comp f → p = q) (z : B) :
    ∃ a b : A, b ≠ 0 ∧ f a = f b * z := by
  let M := A⁰.map f.toMonoidHom
  let R := Localization M
  let F := FractionRing A
  have one : (1 : R) ≠ 0 := by
    intro h
    obtain ⟨⟨_,b,hb,rfl⟩,e⟩ := (IsLocalization.eq_iff_exists M R (x := 1) (y := 0)).mp
      (by rw [map_one,map_zero,h])
    rw [mul_one,mul_zero] at e
    exact nonZeroDivisors.ne_zero hb (hi (e.trans (map_zero f).symm))
  let g := (algebraMap B R).comp f.toRingHom
  have hg (s : A⁰) : IsUnit (g s) :=
    IsLocalization.map_units R (⟨f s, s, s.property,rfl⟩ : M)
  let j : F →+* R := IsLocalization.lift hg
  let := j.toAlgebra
  have ext (a : A) : algebraMap F R (algebraMap A F a) = algebraMap B R (f a) :=
    IsLocalization.lift_eq hg a
  have : IsScalarTower K F R := by
    apply IsScalarTower.of_algebraMap_eq
    intro k
    rw [IsScalarTower.algebraMap_apply K A F,ext,AlgHom.commutes,
      IsScalarTower.algebraMap_apply K B R]
  let l : R →ₐ[F] R ⊗[F] R := includeLeft
  let r : R →ₐ[F] R ⊗[F] R := includeRight
  let t := IsScalarTower.toAlgHom K B R
  have eq : (l.restrictScalars K).comp t = (r.restrictScalars K).comp t := by
    apply hm
    apply AlgHom.ext
    intro a
    change l (algebraMap B R (f a)) = r (algebraMap B R (f a))
    rw [← ext,AlgHom.commutes,AlgHom.commutes]
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one F one
  have he : algebraMap B R z ⊗ₜ[F] (1 : R) = 1 ⊗ₜ[F] algebraMap B R z :=
    DFunLike.congr_fun eq z
  have hs := congrArg (slice u) he
  rw [slice_tmul,slice_tmul,hu,one_smul,Algebra.smul_def,mul_one] at hs
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective A (u (algebraMap B R z))
  have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hn : algebraMap A F b ≠ 0 := (IsFractionRing.to_map_eq_zero_iff.not).mpr hb₀
  have e := congrArg (algebraMap F R) ((div_eq_iff hn).mp hab)
  rw [map_mul,ext,ext,hs,mul_comm,← map_mul] at e
  obtain ⟨⟨_,s,hs₀,rfl⟩,es⟩ := (IsLocalization.eq_iff_exists M R).mp e
  refine ⟨s*a,s*b,mul_ne_zero (nonZeroDivisors.ne_zero hs₀) hb₀,?_⟩
  rw [map_mul,map_mul,mul_assoc]
  exact es

variable {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {c : G.Point K → G.Point K → K}

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem trivial_intersection {r : ℕ} (T : G.Torus r) (η : Lattice r)
    {R : Type} [CommRing R] [Algebra K R] {x : G.Point R}
    (hl : x ∈ ((Hull.incl (T.rising (-η))).point (R := R)).range)
    (hu : x ∈ ((Hull.incl (T.half η)).point (R := R)).range) : x = 1 := by
  have hh : x ∈ ((Hull.incl (T.half (-η))).point (R := R)).range := by
    rw [Hull.points] at hl ⊢
    exact fun _ ha => hl _ fun y hy => ha _ (T.rising_half _ hy)
  have ht : x ∈ (T.splitMap.hom R).range := by
    rw [T.splitMap_range,← T.half_intersection_scheme η]
    exact ⟨hu,hh⟩
  obtain ⟨t,ht⟩ := ht
  obtain ⟨u,hu⟩ := hl
  have eq : (t,(1 : (Hull.scheme (T.rising (-η))).Point R)) = (1,u) :=
    (Torus.unique_product (T := T) (η := -η) rfl hh).unique
      (by rw [map_one,mul_one,ht]) (by rw [map_one,one_mul,hu])
  have et : t = 1 := congrArg Prod.fst eq
  rw [←ht,et,map_one]

theorem factor_unique {r : ℕ} (T : G.Torus r) (η : Lattice r)
    {R : Type} [CommRing R] [Algebra K R]
    (l m : (Hull.scheme (T.rising (-η))).Point R) (u v : (Hull.scheme (T.half η)).Point R)
    (he : (Hull.incl (T.rising (-η))).point l * (Hull.incl (T.half η)).point u =
          (Hull.incl (T.rising (-η))).point m * (Hull.incl (T.half η)).point v) :
    l = m ∧ u = v := by
  let L := (Hull.incl (T.rising (-η))).point (R := R)
  let U := (Hull.incl (T.half η)).point (R := R)
  have e : L (m⁻¹*l) = U (v*u⁻¹) := by
    rw [map_mul,map_mul,map_inv,map_inv]
    calc
      _ = L m⁻¹ * (L l * U u) * (U u)⁻¹ := by rw [map_inv]; group
      _ = _ := by rw [show L l * U u = L m * U v from he,map_inv]; group
  have h := trivial_intersection T η (x := L (m⁻¹*l)) ⟨_,rfl⟩ ⟨_,e.symm⟩
  have hm : m⁻¹*l = 1 := Hull.point_inj _ (h.trans (map_one L).symm)
  have hu : v*u⁻¹ = 1 := Hull.point_inj _ (e.symm.trans (h.trans (map_one U).symm))
  exact ⟨(inv_mul_eq_one.mp hm).symm,(mul_inv_eq_one.mp hu).symm⟩

variable [IsDomain A]

/-- A quotient on G agreeing with the cocycle on opposite factors. -/
theorem rational (g : Geometry d) (h : Regular c) :
    ∃ a b : A, b ≠ 0 ∧ ∀ l ∈ F.T.rising (-d.twiceRho), ∀ u ∈ F.T.half d.twiceRho,
      (l*u).eval a = (l*u).eval b * c l u := by
  let L := F.T.rising (-d.twiceRho)
  let U := F.T.half d.twiceRho
  let D := Hull.Coord L ⊗[K] Hull.Coord U
  let l : G.Point D := (Hull.incl L).point ⟨includeLeft⟩
  let u : G.Point D := (Hull.incl U).point ⟨includeRight⟩
  let f := (l*u).eval
  have mono {R : Type} [CommRing R] [Algebra K R] (p q : D →ₐ[K] R)
      (he : p.comp f = q.comp f) : p = q := by
    have hp : Point.extend p (l*u) = Point.extend q (l*u) := Point.ext he
    rw [map_mul,map_mul] at hp
    have e := factor_unique F.T d.twiceRho
      ⟨p.comp includeLeft⟩ ⟨q.comp includeLeft⟩ ⟨p.comp includeRight⟩ ⟨q.comp includeRight⟩ hp
    exact Algebra.TensorProduct.ext (congrArg Point.eval e.1) (congrArg Point.eval e.2)
  let specialize {x y : G.Point K} (hx : x ∈ L) (hy : y ∈ U) : D →ₐ[K] K :=
    productMap (Hull.member L hx).eval (Hull.member U hy).eval
  have spec {x y : G.Point K} (hx : x ∈ L) (hy : y ∈ U) :
      Point.extend (specialize hx hy) l = x ∧ Point.extend (specialize hx hy) u = y := by
    constructor
    · exact Point.ext (AlgHom.ext (fun a =>
        product_left (Hull.member L hx).eval (Hull.member U hy).eval (Hull.π L a)))
    exact Point.ext (AlgHom.ext (fun a =>
      product_right (Hull.member L hx).eval (Hull.member U hy).eval (Hull.π U a)))
  have spec_f {x y : G.Point K} (hx : x ∈ L) (hy : y ∈ U) (a : A) :
      specialize hx hy (f a) = (x*y).eval a := by
    change (Point.extend (specialize hx hy) (l*u)).eval a = _
    rw [map_mul,(spec hx hy).1,(spec hx hy).2]
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    apply BigCell.dense g
    intro x hx t y hy
    have ht : F.T.τ t * y ∈ U :=
      U.mul_mem (F.T.torus_half _ ⟨t,rfl⟩) (F.T.rising_half _ (upper_le g hy))
    rw [mul_assoc,← spec_f (lower_le g hx) ht,ha,map_zero]
  obtain ⟨z,hz⟩ := h.tensor
  obtain ⟨a,b,hb,he⟩ := denominator f inj mono (productMap l.eval u.eval z)
  refine ⟨a,b,hb,fun x hx y hy => ?_⟩
  have ee := congrArg (specialize hx hy) he
  have el : (specialize hx hy).comp l.eval = x.eval := congrArg Point.eval (spec hx hy).1
  have eu : (specialize hx hy).comp u.eval = y.eval := congrArg Point.eval (spec hx hy).2
  rw [map_mul,spec_f,spec_f,product_apply,el,eu,← hz] at ee
  exact ee

#print axioms denominator
#print axioms factor_unique
#print axioms rational
end SpringerCocycle
