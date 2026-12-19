import CharTwo.CentralIsogeny
import CharTwo.BarScalarNatural
import CharTwo.UntwistCoaction
import CharTwo.ConeAction
import CharTwo.VertexInducedAction
import CharTwo.DirectA
import CharTwo.ActionPullback
import CharTwo.VertexMatrixConeDerivative

/-!
# Scheme-theoretic kernel invariants and Frobenius descent

For any homomorphism `π : L.Hom G`, the scheme-theoretic `ker π`-invariants of a
rational `L`-algebra action `X` consist of elements fixed by every test-algebra
point in `ker π`. We establish:
* reflection of kernel invariants along injective equivariant homomorphisms;
* identification of `ker π`-invariants of `L.leftRegular` with `π.pull.range`
  for a central isogeny;
* equivalence between `ker(π^{(1)})`-invariants of a Frobenius-factored action
  and `ker π`-invariants of its inverse scalar twist over an algebraically closed
  field of characteristic two;
* triviality of the unmodified conjugation action of `ker π` on `L.H`,
  `L.FirstExt`, and `L.T` for any central isogeny of a connected reductive group.
-/

namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct Relative
noncomputable section
set_option autoImplicit false

variable {K A B C D R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

namespace Hom
variable {L : AffineGroup K A} {G : AffineGroup K B} (π : L.Hom G)

/-- Scheme-theoretic `ker π`-invariants of a rational `L`-algebra action, tested
on every commutative `K`-algebra (including algebras with nilpotents). -/
def kernelFixed (X : L.AlgebraAction C) : Subalgebra K C where
  carrier := {x | ∀ (R : Type) [CommRing R] [Algebra K R] (p : C →ₐ[K] R)
    (c : L.Point R), π.point c = 1 → X.point p c x = p x}
  algebraMap_mem' k _ _ _ p c _ := by rw [AlgHom.commutes, AlgHom.commutes]
  zero_mem' _ _ _ p c _ := by rw [map_zero, map_zero]
  one_mem' _ _ _ p c _ := by rw [map_one, map_one]
  add_mem' hx hy R _ _ p c hc := by rw [map_add, map_add, hx R p c hc, hy R p c hc]
  mul_mem' hx hy R _ _ p c hc := by rw [map_mul, map_mul, hx R p c hc, hy R p c hc]

theorem mem_kernelFixed (X : L.AlgebraAction C) (x : C) :
    x ∈ π.kernelFixed X ↔ ∀ (R : Type) [CommRing R] [Algebra K R] (p : C →ₐ[K] R)
      (c : L.Point R), π.point c = 1 → X.point p c x = p x := Iff.rfl

/-- Over a field, the tensor product of two injective algebra maps is injective. -/
private theorem map_tensor_injective {E F : Type} [CommRing E] [Algebra K E]
    [CommRing F] [Algebra K F] {f : C →ₐ[K] D} {g : E →ₐ[K] F}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Algebra.TensorProduct.map f g) := by
  obtain ⟨lf, hlf⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hslice (u : C →ₗ[K] K) (t : C ⊗[K] E) :
      CharTwo.slice (u.comp lf) (Algebra.TensorProduct.map f g t) = g (CharTwo.slice u t) := by
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c e =>
      rw [Algebra.TensorProduct.map_tmul, CharTwo.slice_tmul, CharTwo.slice_tmul, map_smul,
        LinearMap.comp_apply]
      have hc : lf (f c) = c := LinearMap.congr_fun hlf c
      rw [hc]
  intro t₁ t₂ h
  apply CharTwo.slice_ext
  intro u
  apply hg
  rw [← hslice u t₁, ← hslice u t₂, h]

/-- An injective equivariant homomorphism reflects `ker π`-invariants exactly. -/
theorem mem_kernelFixed_of_injective {X : L.AlgebraAction C} {Y : L.AlgebraAction D}
    {f : C →ₐ[K] D} (hf : Function.Injective f) (he : X.Equivariant Y f) (x : C) :
    x ∈ π.kernelFixed X ↔ f x ∈ π.kernelFixed Y := by
  constructor
  · intro hx R _ _ p c hc
    have h2 := DFunLike.congr_fun (he p c) x
    exact h2.trans (hx R (p.comp f) c hc)
  · intro hfx R _ _ p c hc
    let c' : L.Point (D ⊗[K] R) := Point.extend (includeRight (R := K) (A := D) (B := R)) c
    have hc' : π.point c' = 1 := by
      change Point.extend (includeRight (R := K) (A := D) (B := R)) (π.point c) = 1
      rw [hc, map_one]
    have hDR : Y.point includeLeft c' (f x) = f x ⊗ₜ[K] (1 : R) := hfx (D ⊗[K] R) includeLeft c' hc'
    have hmap : Algebra.TensorProduct.map (AlgHom.id K D) c.eval (Y.ρ (f x)) =
        f x ⊗ₜ[K] (1 : R) := by
      have eq (t : D ⊗[K] A) : productMap (includeLeft (S := K) (A := D) (B := R)) c'.eval t =
          Algebra.TensorProduct.map (AlgHom.id K D) c.eval t := by
        induction t using TensorProduct.inductionOn with
        | add s u hs hu => rw [map_add, map_add, hs, hu]
        | tmul d a =>
          rw [productMap_apply_tmul, Algebra.TensorProduct.map_tmul]
          change (d ⊗ₜ[K] (1 : R)) * ((1 : D) ⊗ₜ[K] c.eval a) = d ⊗ₜ[K] c.eval a
          rw [tmul_mul_tmul, mul_one, one_mul]
      exact (eq (Y.ρ (f x))).symm.trans hDR
    have hco : Y.ρ (f x) = Algebra.TensorProduct.map f (AlgHom.id K A) (X.ρ x) :=
      AlgebraAction.equivariant_iff.mp he x
    have hcomp (t : C ⊗[K] A) :
        Algebra.TensorProduct.map (AlgHom.id K D) c.eval
          (Algebra.TensorProduct.map f (AlgHom.id K A) t) =
        Algebra.TensorProduct.map f (AlgHom.id K R)
          (Algebra.TensorProduct.map (AlgHom.id K C) c.eval t) := by
      induction t using TensorProduct.inductionOn with
      | add s u hs hu => simp only [map_add, hs, hu]
      | tmul y a => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rw [hco, hcomp] at hmap
    have hCR : Algebra.TensorProduct.map (AlgHom.id K C) c.eval (X.ρ x) = x ⊗ₜ[K] (1 : R) := by
      apply map_tensor_injective (f := f) (g := AlgHom.id K R) hf Function.injective_id
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact hmap
    have hprod (t : C ⊗[K] A) :
        productMap p (AlgHom.id K R) (Algebra.TensorProduct.map (AlgHom.id K C) c.eval t) =
          productMap p c.eval t := by
      induction t using TensorProduct.inductionOn with
      | add s u hs hu => simp only [map_add, hs, hu]
      | tmul y a =>
        rw [Algebra.TensorProduct.map_tmul, productMap_apply_tmul, productMap_apply_tmul]
        rfl
    have hres := congrArg (productMap p (AlgHom.id K R)) hCR
    rw [hprod, productMap_apply_tmul, AlgHom.id_apply, mul_one] at hres
    exact hres

/-- Equivariance along `π` places the image inside `ker π`-invariants. -/
theorem range_le_kernelFixed {X : L.AlgebraAction C} {Y : G.AlgebraAction D}
    {f : D →ₐ[K] C} (h : X.Over Y π f) : f.range ≤ π.kernelFixed X := by
  rintro _ ⟨d, rfl⟩ R _ _ p c hc
  have e := DFunLike.congr_fun (h p c) d
  rw [AlgHom.comp_apply, hc, Y.point_one] at e
  exact e

section CharTwo
variable [CharP K 2]

/-- The Frobenius twist `π^{(1)} : L^{(1)} → G^{(1)}` of a homomorphism `π : L → G`. -/
def frobeniusTwist : L.frobeniusTwist.Hom G.frobeniusTwist :=
  π.scalarExtension (Relative.Scalars K)

theorem frobeniusTwist_pull_gen (b : B) :
    π.frobeniusTwist.pull (gen K B b) = gen K A (π.pull b) :=
  π.scalarExtension_pull (Relative.Scalars K) 1 b

theorem frobeniusTwist_comp_relativeFrobenius :
    π.frobeniusTwist.comp L.relativeFrobenius = G.relativeFrobenius.comp π := by
  apply Hom.ext
  apply Relative.ext K B
  intro b
  rw [Hom.comp_pull, Hom.comp_pull, π.frobeniusTwist_pull_gen,
    L.relativeFrobenius_gen, G.relativeFrobenius_gen, map_pow]

theorem untwistPoint_frobeniusTwist (g : L.frobeniusTwist.Point R) :
    G.untwistPoint R (π.frobeniusTwist.point g) = π.point (L.untwistPoint R g) := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [G.untwistPoint_eval, Hom.point_eval, Hom.point_eval, π.frobeniusTwist_pull_gen,
    L.untwistPoint_eval]

end CharTwo
end Hom

section FrobeniusEquiv
variable [CharP K 2] [IsAlgClosed K]

/-- Inverse of the Frobenius endomorphism on an algebraically closed field of
characteristic two. -/
def frobInv (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] : K ≃+* K :=
  RingEquiv.ofBijective (frobenius K 2)
    ⟨frobenius_inj K 2, fun c => IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)⟩

theorem frobInv_sq (c : K) : ((frobInv K).symm c) ^ 2 = c :=
  (frobInv K).apply_symm_apply c

/-- Re-scalarization of a `K`-algebra `R` by `c ↦ c^{1/2}`, so that
`Untwist K (TwistUp K R)` recovers `R` with its original `K`-algebra structure. -/
def TwistUp (_K R : Type) := R

namespace TwistUp
instance : CommRing (TwistUp K R) := inferInstanceAs (CommRing R)

instance : Algebra K (TwistUp K R) :=
  RingHom.toAlgebra ((algebraMap K R).comp (frobInv K).symm.toRingHom)

/-- Canonical `K`-algebra equivalence `Untwist K (TwistUp K R) ≃ₐ[K] R`. -/
def toBase (K R : Type) [Field K] [CharP K 2] [IsAlgClosed K] [CommRing R] [Algebra K R] :
    Untwist K (TwistUp K R) ≃ₐ[K] R where
  __ := RingEquiv.refl R
  commutes' c := by
    change algebraMap K R ((frobInv K).symm (c ^ 2)) = algebraMap K R c
    exact congrArg (algebraMap K R) ((frobInv K).symm_apply_apply c)

theorem toBase_of (r : R) : toBase K R (Untwist.of K (TwistUp K R) r) = r := rfl
end TwistUp

/-- Over an algebraically closed field of characteristic two, `ker(π^{(1)})`-invariants
of the Frobenius-factored action match `ker π`-invariants of the inverse scalar twist. -/
theorem Hom.mem_kernelFixed_frobeniusTwist_iff {L : AffineGroup K A} {G : AffineGroup K B}
    [Algebra.FiniteType K A] (π : L.Hom G) (X : L.AlgebraAction C) (s : L.Smooth)
    (hf : Representation.FactorsFrobenius X.rep) {Y : L.frobeniusTwist.AlgebraAction C}
    (hy : X.Over Y L.relativeFrobenius (AlgHom.id K C)) (x : C) :
    x ∈ π.frobeniusTwist.kernelFixed Y ↔
      Untwist.of K C x ∈ π.kernelFixed (X.untwist s hf) := by
  constructor
  · intro hx R _ _ p c hc
    let e : Untwist K (TwistUp K R) ≃ₐ[K] R := TwistUp.toBase K R
    let p₀ : C →ₐ[K] TwistUp K R := Untwist.backward (e.symm.toAlgHom.comp p)
    let c₀ : L.frobeniusTwist.Point (TwistUp K R) :=
      (L.untwistPoint (TwistUp K R)).symm (Point.extend e.symm.toAlgHom c)
    have hc₀ : π.frobeniusTwist.point c₀ = 1 := by
      apply (G.untwistPoint (TwistUp K R)).injective
      rw [π.untwistPoint_frobeniusTwist, MulEquiv.apply_symm_apply, map_one]
      change Point.extend e.symm.toAlgHom (π.point c) = 1
      rw [hc, map_one]
    have hact := X.untwist_points s hf hy p₀ c₀
    have hp₀ : Untwist.forward p₀ = e.symm.toAlgHom.comp p := AlgHom.ext fun _ => rfl
    have hc₀' : L.untwistPoint (TwistUp K R) c₀ = Point.extend e.symm.toAlgHom c :=
      (L.untwistPoint (TwistUp K R)).apply_symm_apply _
    rw [hp₀, hc₀'] at hact
    have hext := (X.untwist s hf).point_extend p c e.symm.toAlgHom
    have hval := DFunLike.congr_fun (hext.trans hact) (Untwist.of K C x)
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Untwist.forward_apply, Untwist.val_of,
      hx (TwistUp K R) p₀ c₀ hc₀] at hval
    have hres := congrArg e hval
    rw [AlgEquiv.apply_symm_apply] at hres
    exact hres
  · intro hx R _ _ p c hc
    have hact := X.untwist_points s hf hy p c
    have hc' : π.point (L.untwistPoint R c) = 1 := by
      rw [← π.untwistPoint_frobeniusTwist, hc, map_one]
    have hval := DFunLike.congr_fun hact (Untwist.of K C x)
    rw [hx (Untwist K R) (Untwist.forward p) (L.untwistPoint R c) hc'] at hval
    exact (Untwist.of K R).injective hval.symm

/-- Equivariance along `π` descends to both the untwisted actions and the
Frobenius-factored actions. -/
theorem AlgebraAction.Over.untwist {L : AffineGroup K A} {G : AffineGroup K B}
    [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {X : L.AlgebraAction C} {Y : G.AlgebraAction D} {π : L.Hom G} {f : D →ₐ[K] C}
    (h : X.Over Y π f) (s : L.Smooth) (t : G.Smooth)
    (hx : Representation.FactorsFrobenius X.rep) (hy : Representation.FactorsFrobenius Y.rep) :
    (X.untwist s hx).Over (Y.untwist t hy) π (Untwist.extend f) := by
  rw [AlgebraAction.over_tensor]
  intro d
  apply (L.separating_of_smooth s).specialize_ext
  intro g
  change (X.untwist s hx).act g (Untwist.extend f d) = _
  have hspec (z : Untwist K D ⊗[K] B) :
      specialize (Untwist K C) g (Algebra.TensorProduct.map (Untwist.extend f) π.pull z) =
        Untwist.extend f (specialize (Untwist K D) (π.point g) z) := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y b =>
      rw [Algebra.TensorProduct.map_tmul, specialize_simple, specialize_simple, map_smul,
        Hom.point_eval]
  rw [hspec]
  change (X.untwist s hx).act g (Untwist.of K C (f d.val)) =
    Untwist.of K C (f ((Y.untwist t hy).act (π.point g) d).val)
  rw [X.untwist_act, Y.untwist_act, Untwist.val_of, Untwist.val_of]
  have e : X.act g (f d.val) = f (Y.act (π.point g) d.val) := by
    rw [AlgebraAction.act_apply, AlgebraAction.act_apply]
    exact AlgebraAction.over_action.mp h (Dual.ofLin L g.eval.toLinearMap) d.val
  exact congrArg (Untwist.of K C) e

omit [IsAlgClosed K] in
theorem AlgebraAction.Over.frobeniusTwist {L : AffineGroup K A} {G : AffineGroup K B}
    [Algebra.FiniteType K A]
    {X : L.AlgebraAction C} {Y : G.AlgebraAction D} {π : L.Hom G} {f : D →ₐ[K] C}
    (h : X.Over Y π f) (s : L.Smooth)
    {X' : L.frobeniusTwist.AlgebraAction C} {Y' : G.frobeniusTwist.AlgebraAction D}
    (hx : X.Over X' L.relativeFrobenius (AlgHom.id K C))
    (hy : Y.Over Y' G.relativeFrobenius (AlgHom.id K D)) :
    X'.Over Y' π.frobeniusTwist f := by
  rw [AlgebraAction.over_tensor]
  intro d
  apply Hom.map_tensor_injective (f := AlgHom.id K C) (g := L.relativeFrobenius.pull)
    Function.injective_id (L.relativeFrobenius_injective s)
  have h1 : Algebra.TensorProduct.map (AlgHom.id K C) L.relativeFrobenius.pull (X'.ρ (f d)) =
      X.ρ (f d) := by
    have := AlgebraAction.over_tensor.mp hx (f d)
    simpa only [AlgHom.id_apply] using this.symm
  have h2 : Algebra.TensorProduct.map (AlgHom.id K C) L.relativeFrobenius.pull
      (Algebra.TensorProduct.map f π.frobeniusTwist.pull (Y'.ρ d)) =
      Algebra.TensorProduct.map f π.pull (Y.ρ d) := by
    have hcomp : π.pull.comp G.relativeFrobenius.pull =
        L.relativeFrobenius.pull.comp π.frobeniusTwist.pull :=
      congrArg Hom.pull π.frobeniusTwist_comp_relativeFrobenius.symm
    have hY := AlgebraAction.over_tensor.mp hy d
    simp only [AlgHom.id_apply] at hY
    rw [hY]
    generalize Y'.ρ d = t
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul y b =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hb := DFunLike.congr_fun hcomp b
      rw [AlgHom.comp_apply, AlgHom.comp_apply] at hb
      rw [hb]
  change Algebra.TensorProduct.map (AlgHom.id K C) L.relativeFrobenius.pull (X'.ρ (f d)) =
    Algebra.TensorProduct.map (AlgHom.id K C) L.relativeFrobenius.pull
      (Algebra.TensorProduct.map f π.frobeniusTwist.pull (Y'.ρ d))
  rw [h1, h2]
  exact AlgebraAction.over_tensor.mp h d

end FrobeniusEquiv

namespace CentralIsogeny
variable {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G} (hπ : CentralIsogeny π)
include hπ

/-- On the coordinate algebra `A = k[L]` with left translation, the scheme-theoretic
`ker π`-invariants are precisely `π.pull.range = k[G]`. -/
theorem kernelFixed_leftRegular : π.kernelFixed L.leftRegular = π.pull.range := by
  ext a
  rw [Hom.mem_kernelFixed, hπ.leftInvariants_eq]
  constructor
  · intro h R _ _ x c hc
    have hc' : π.point c⁻¹ = 1 := by rw [map_inv, hc, inv_one]
    have e := h R x.eval c⁻¹ hc'
    rw [L.leftRegular_point c⁻¹ x, inv_inv] at e
    exact e
  · intro h R _ _ p c hc
    have hc' : π.point c⁻¹ = 1 := by rw [map_inv, hc, inv_one]
    have e := h R ⟨p⟩ c⁻¹ hc'
    rw [L.leftRegular_point c ⟨p⟩]
    exact e

/-- The unmodified conjugation action of `ker π` on `k[L]` is trivial. -/
theorem kernelFixed_conjugation : π.kernelFixed L.conjugation = ⊤ := by
  apply top_unique
  intro a _ R _ _ p c hc
  rw [L.conjugation_point]
  have hcomm := Subgroup.mem_center_iff.mp (hπ.central R c hc) ⟨p⟩
  change (c⁻¹ * (⟨p⟩ : L.Point R) * c).eval a = p a
  rw [mul_assoc, hcomm, inv_mul_cancel_left]

omit [CommRing B] [Algebra K B] hπ in
/-- Slope of left multiplication by a constant point on `Trunc R 2`. -/
private theorem slope_constant_mul (g : L.Point R) (z : L.Point (Symbol.Jets.Trunc R 2)) (a : A) :
    DualTest.slope K R ((Point.extend (DualTest.constant K R) g * z).eval a) =
      L.conv g.eval.toLinearMap ((DualTest.slope K R).comp z.eval.toLinearMap) a := by
  rw [Point.mul_eval, L.conv_apply]
  generalize L.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s u hs hu => simp only [map_add, hs, hu]
  | tmul a₁ a₂ =>
    rw [productMap_apply_tmul, pair_tmul, DualTest.slope_mul, Point.extend_eval,
      DualTest.origin_constant, DualTest.slope_constant, mul_zero, add_zero]
    rfl

omit [CommRing B] [Algebra K B] hπ in
/-- Slope of right multiplication by a constant point on `Trunc R 2`. -/
private theorem slope_mul_constant (z : L.Point (Symbol.Jets.Trunc R 2)) (g : L.Point R) (a : A) :
    DualTest.slope K R ((z * Point.extend (DualTest.constant K R) g).eval a) =
      L.conv ((DualTest.slope K R).comp z.eval.toLinearMap) g.eval.toLinearMap a := by
  rw [Point.mul_eval, L.conv_apply]
  generalize L.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add s u hs hu => simp only [map_add, hs, hu]
  | tmul a₁ a₂ =>
    rw [productMap_apply_tmul, pair_tmul, DualTest.slope_mul, Point.extend_eval,
      DualTest.origin_constant, DualTest.slope_constant, mul_zero, zero_add, mul_comm]
    rfl

/-- Any test-algebra point in `ker π` acts trivially on derivations via `L.adj`. -/
theorem adj_eq_self {c : L.Point R} (hc : π.point c = 1) {v : A →ₗ[K] R}
    (hv : DerivesAt (1 : L.Point R) v) : L.adj c v = v := by
  let c' : L.Point (Symbol.Jets.Trunc R 2) := Point.extend (DualTest.constant K R) c
  have hc' : π.point c' = 1 := by
    change Point.extend (DualTest.constant K R) (π.point c) = 1
    rw [hc, map_one]
  let x : L.Point (Symbol.Jets.Trunc R 2) := DualTest.point hv
  have hcomm := Subgroup.mem_center_iff.mp (hπ.central _ c' hc') x
  have hconj : c'⁻¹ * x * c' = x := by rw [mul_assoc, hcomm, inv_mul_cancel_left]
  apply LinearMap.ext
  intro a
  have hs := congrArg (fun p : L.Point (Symbol.Jets.Trunc R 2) => DualTest.slope K R (p.eval a)) hconj
  rw [slope_mul_constant] at hs
  have hleft : (DualTest.slope K R).comp (c'⁻¹ * x).eval.toLinearMap =
      L.conv (c⁻¹).eval.toLinearMap v := by
    apply LinearMap.ext
    intro b
    have hci : c'⁻¹ = Point.extend (DualTest.constant K R) c⁻¹ :=
      (map_inv (Point.extend (DualTest.constant K R)) c).symm
    change DualTest.slope K R ((c'⁻¹ * x).eval b) = _
    rw [hci, slope_constant_mul, DualTest.point_slope hv]
  rw [hleft] at hs
  have hrhs : DualTest.slope K R (x.eval a) = v a :=
    LinearMap.congr_fun (DualTest.point_slope hv) a
  exact hs.trans hrhs

section CharTwoTrivial
variable [CharP K 2] [Algebra.FiniteType K A]

theorem kernelFixed_involution (s : L.Smooth) : π.kernelFixed (L.involutionAction s) = ⊤ := by
  apply top_unique
  intro x _ R _ _ p c hc
  obtain ⟨a, rfl⟩ := Inversion.restrict_surjective L.σ x
  have e := DFunLike.congr_fun (L.involution_point s p c) a
  rw [AlgHom.comp_apply] at e
  have hcomm := Subgroup.mem_center_iff.mp (hπ.central R c hc) (Point.extend p L.universalI)
  rw [mul_assoc, hcomm, inv_mul_cancel_left] at e
  exact e

theorem kernelFixed_cone (s : L.Smooth) : π.kernelFixed (L.coneAction s) = ⊤ := by
  apply top_unique
  intro x _ R _ _ p c hc
  obtain ⟨a, rfl⟩ := L.polyD.restrict_surjective x
  have hv := L.cone_point s p c
  rw [hπ.adj_eq_self hc (L.vector_derives _)] at hv
  have heq := L.vector_injective hv
  exact DFunLike.congr_fun heq a

theorem kernelFixed_tate (red : L.Reductive) : π.kernelFixed L.tateAction = ⊤ := by
  apply top_unique
  intro x _
  have hcomp := (Direct.comparison red).comparison (Direct.maps red)
  have heq : L.tateAction.Equivariant (L.involutionAction red.smooth)
      ((L.involutionAction red.smooth).firstInvariants.val.comp (Direct.maps red).tate.toAlgHom) := by
    obtain ⟨X, hX, hR⟩ := hcomp.tate
    intro R _ _ p g
    rw [← AlgHom.comp_assoc, hX p g, hR.forward (p.comp _) g, AlgHom.comp_assoc]
  have hinj : Function.Injective
      ((L.involutionAction red.smooth).firstInvariants.val.comp (Direct.maps red).tate.toAlgHom) :=
    Subtype.val_injective.comp (Direct.maps red).tate.injective
  rw [π.mem_kernelFixed_of_injective hinj heq, hπ.kernelFixed_involution red.smooth]
  trivial

theorem kernelFixed_ext (red : L.Reductive) : π.kernelFixed L.extAction = ⊤ := by
  apply top_unique
  intro x _
  have hcomp := (Direct.comparison red).comparison (Direct.maps red)
  have heq : L.extAction.Equivariant (L.coneAction red.smooth)
      ((L.coneAction red.smooth).firstInvariants.val.comp (Direct.maps red).cup.toAlgHom) := by
    obtain ⟨X, hX, hR⟩ := hcomp.cup
    intro R _ _ p g
    rw [← AlgHom.comp_assoc, hX p g, hR.forward (p.comp _) g, AlgHom.comp_assoc]
  have hinj : Function.Injective
      ((L.coneAction red.smooth).firstInvariants.val.comp (Direct.maps red).cup.toAlgHom) :=
    Subtype.val_injective.comp (Direct.maps red).cup.injective
  rw [π.mem_kernelFixed_of_injective hinj heq, hπ.kernelFixed_cone red.smooth]
  trivial

theorem kernelFixed_cup (red : L.Reductive) : π.kernelFixed L.cupAction = ⊤ := by
  apply top_unique
  intro x _
  have heq : L.cupAction.Equivariant L.extAction L.barExt.toAlgHom := L.bar_to_ext
  rw [π.mem_kernelFixed_of_injective L.barExt.injective heq, hπ.kernelFixed_ext red]
  trivial

end CharTwoTrivial
end CentralIsogeny
end
end CharTwo.AffineGroup
