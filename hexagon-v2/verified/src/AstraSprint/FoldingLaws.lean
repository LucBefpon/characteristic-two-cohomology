import CharTwo.GroupFunctor
import CharTwo.VertexSchemeHom
import CharTwo.VertexOrbitEta
import CharTwo.CascadePath
import CharTwo.LocalAd

/-!
# From a polynomial path to a homomorphism from the additive group

The two field identities used in Proposition 6.1 can be tested universally.
Multiplication is tested on the affine plane and dilation on the product
of the multiplicative and additive groups. No reducedness of the target
or of the test algebra is needed.
-/
namespace CharTwo.AstraSprint
open CharTwo.AffineGroup Polynomial
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

def additiveFunctor (K : Type) [Field K] : GroupFunctor K where
  obj R _ _ := Multiplicative R
  group _ _ _ := inferInstance
  map {_ _ _ _ _ _} f :=
    { toFun := fun r => Multiplicative.ofAdd (f r.toAdd)
      map_one' := congrArg Multiplicative.ofAdd (map_zero f)
      map_mul' := fun r s => congrArg Multiplicative.ofAdd (map_add f r.toAdd s.toAdd) }
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

def additiveCoordinates (K : Type) [Field K] :
    (additiveFunctor K).Coordinates K[X] where
  chart R _ _ :=
    { toFun := fun f => Multiplicative.ofAdd (f X)
      invFun := fun r => aeval r.toAdd
      left_inv := fun _ => Polynomial.algHom_ext (aeval_X _)
      right_inv := fun (r : Multiplicative R) =>
        congrArg Multiplicative.ofAdd (aeval_X (R := K) r.toAdd) }
  natural _ _ := rfl

/-- The additive group scheme with coordinate algebra K[X]. -/
def additiveLine (K : Type) [Field K] : AffineGroup K K[X] :=
  (additiveCoordinates K).groupScheme

variable {K A S R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def linePoint (K : Type) [Field K] [Algebra K R] (t : R) :
    (additiveLine K).Point R := ⟨aeval t⟩

theorem linePoint_eval (p : (additiveLine K).Point R) :
    linePoint K (p.eval X) = p :=
  Point.ext (Polynomial.algHom_ext (aeval_X _))

theorem linePoint_add (x y : R) :
    linePoint K (x + y) = linePoint K x * linePoint K y := by
  exact ((additiveCoordinates K).points R).symm.map_mul
    (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

theorem linePoint_zero : linePoint K (0 : R) = 1 :=
  ((additiveCoordinates K).points R).symm.map_one

theorem linePoint_extend (f : R →ₐ[K] S) (x : R) :
    Point.extend f (linePoint K x) = linePoint K (f x) := by
  apply Point.ext
  apply Polynomial.algHom_ext
  change f (aeval x (X : K[X])) = aeval (f x) (X : K[X])
  rw [aeval_X, aeval_X]

theorem linePoint_ground (t : K) (p : G.Point K[X]) :
    Point.extend (linePoint K t).eval p = Point.specializeAt t p := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.extend_eval, Point.specializeAt_eval]
  exact congrFun (Polynomial.coe_aeval_eq_eval t) (p.eval a)

variable [Infinite K]

theorem additiveLine_separating (K : Type) [Field K] [Infinite K] :
    (additiveLine K).separating := by
  intro f g h
  apply Polynomial.funext
  intro t
  change aeval t f = aeval t g
  exact h (linePoint K t)

/-- Interpreting the polynomial path as an actual affine group morphism. -/
def pathHom (P : G.Point K[X]) (h : ∀ x y : K,
    Point.specializeAt (x + y) P = Point.specializeAt x P * Point.specializeAt y P) :
    (additiveLine K).Hom G :=
  Hom.ofGround (additiveLine_separating K) P.eval (by
    intro x y
    change Point.extend (x * y).eval P = Point.extend x.eval P * Point.extend y.eval P
    rw [← linePoint_eval x, ← linePoint_eval y, ← linePoint_add,
      linePoint_ground, linePoint_ground, linePoint_ground]
    exact h _ _)

theorem pathHom_ground (P : G.Point K[X]) (h) (t : K) :
    (pathHom P h).point (linePoint K t) = Point.specializeAt t P :=
  linePoint_ground t P

omit [Infinite K] in
theorem map_linePoint (φ : (additiveLine K).Hom G) (f : R →ₐ[K] S) (t : R) :
    Point.extend f (φ.point (linePoint K t)) = φ.point (linePoint K (f t)) := by
  rw [← linePoint_extend]
  rfl

/-- Extend the right scaling convention of (2.4) over every test algebra. -/
theorem line_dilates (φ : (additiveLine K).Hom G)
    (h : ∀ (s : Kˣ) (t : K),
      (F.T.τ (Lattice.cocharacter d.η s))⁻¹ * φ.point (linePoint K t) *
        F.T.τ (Lattice.cocharacter d.η s) = φ.point (linePoint K ((s : K)^2 * t)))
    (s : Rˣ) (t : R) :
    (d.etaAt s)⁻¹ * φ.point (linePoint K t) * d.etaAt s =
      φ.point (linePoint K ((s : R)^2 * t)) := by
  let L := SplitMap.Laurent K 1
  let U := L ⊗[K] K[X]
  let i : L →ₐ[K] U := Algebra.TensorProduct.includeLeft
  let j : K[X] →ₐ[K] U := Algebra.TensorProduct.includeRight
  let z : Uˣ := Units.map i.toRingHom.toMonoidHom (SplitMap.universal K 1 0)
  let b := j X
  let P := (d.etaAt z)⁻¹ * φ.point (linePoint K b) * d.etaAt z
  let Q := φ.point (linePoint K ((z : U)^2 * b))
  have pair {T : Type} [CommRing T] [Algebra K T] (e : U →ₐ[K] T) (w : Tˣ)
      (hw : Units.map e.toRingHom.toMonoidHom z = w) :
      Point.extend e P = (d.etaAt w)⁻¹ * φ.point (linePoint K (e b)) * d.etaAt w ∧
      Point.extend e Q = φ.point (linePoint K ((w : T)^2 * e b)) := by
    have hw' : e (z : U) = (w : T) := congrArg Units.val hw
    constructor
    · dsimp only [P]
      rw [map_mul, map_mul, map_inv, d.etaAt_extend, hw, map_linePoint]
    · change Point.extend e (φ.point _) = _
      rw [map_linePoint, map_mul, map_pow, hw']
  have hu {T : Type} [CommRing T] [Algebra K T]
      (v : Fin 1 → Tˣ) (g : (additiveLine K).Point T) :
      Units.map (Algebra.TensorProduct.productMap (SplitMap.eval K v) g.eval).toRingHom.toMonoidHom z =
        v 0 := by
    refine Eq.trans ?_ (congrFun (SplitMap.tuple_eval (K := K) v) 0)
    apply Units.ext
    exact product_left (SplitMap.eval K v) g.eval _
  have eq : P = Q := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply (additiveLine_separating K).laurent
    intro g v
    let e := Algebra.TensorProduct.productMap (SplitMap.eval K v) g.eval
    change (Point.extend e P).eval a = (Point.extend e Q).eval a
    obtain ⟨hl, hr⟩ := pair e (v 0) (hu v g)
    rw [hl, hr, d.etaAt_ground, h]
  let v : Fin 1 → Rˣ := fun _ => s
  let e := Algebra.TensorProduct.productMap (SplitMap.eval K v) (linePoint K t).eval
  have hb : e b = t := (product_right (SplitMap.eval K v) (linePoint K t).eval X).trans
    (aeval_X t)
  obtain ⟨hl, hr⟩ := pair e s (hu v (linePoint K t))
  rw [eq, hr, hb] at hl
  exact hl.symm

omit [Infinite K] in
theorem line_generic_ground (t : K) :
    Point.specializeAt t (additiveLine K).generic = linePoint K t :=
  (linePoint_ground t _).symm.trans (extend_generic _ _)

/-- The identity curve on the additive group in characteristic two. -/
def lineArc (K : Type) [Field K] [Infinite K] [CharP K 2] : (additiveLine K).Arc K :=
  (additiveLine K).generic.toArc (by rw [line_generic_ground, linePoint_zero])
    (fun t => by
      rw [line_generic_ground]
      apply inv_eq_of_mul_eq_one_right
      rw [← linePoint_add, CharTwo.add_self_eq_zero, linePoint_zero])

theorem lineArc_unit [CharP K 2] (p : K[X]) :
    (lineArc K).tangent.val.lin p = p.coeff 1 := by
  rw [Arc.tangent_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- The second identity in (2.4) over all test rings. The convention for
`G.adj g` is the differential of `x ↦ g⁻¹ x g`. -/
theorem eta_velocity (v : G.lie)
    (h : ∀ s : Kˣ, localAd (F.T.τ (Lattice.cocharacter d.η s))⁻¹ v = (s : K)^2 • v)
    (s : Rˣ) :
    G.adj (d.etaAt s) (G.scalarLie R v) = (s : R)^2 • G.scalarLie R v := by
  let L := SplitMap.Laurent K 1
  let z := SplitMap.universal K 1 0
  let a := G.adj (d.etaAt z) (G.scalarLie L v)
  let b := (z : L)^2 • G.scalarLie L v
  have pair {T : Type} [CommRing T] [Algebra K T] (w : Fin 1 → Tˣ) :
      (SplitMap.eval K w).toLinearMap.comp a =
        G.adj (d.etaAt (w 0)) (G.scalarLie T v) ∧
      (SplitMap.eval K w).toLinearMap.comp b = (w 0 : T)^2 • G.scalarLie T v := by
    let e := SplitMap.eval K w
    have he : Units.map e.toRingHom.toMonoidHom z = w 0 :=
      congrFun (SplitMap.tuple_eval (K := K) w) 0
    have hev : e (z : L) = (w 0 : T) := congrArg Units.val he
    have hv : e.toLinearMap.comp (G.scalarLie L v) = G.scalarLie T v := by
      apply LinearMap.ext
      intro x
      exact e.commutes (v.val.lin x)
    constructor
    · change e.toLinearMap.comp (G.adj _ _) = _
      rw [G.adj_extend, d.etaAt_extend, he, hv]
    · apply LinearMap.ext
      intro x
      simp only [b, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [map_mul, map_pow, hev]
      exact congrArg ((w 0 : T)^2 * ·) (LinearMap.congr_fun hv x)
  have heq : a = b := by
    apply LinearMap.ext
    intro x
    apply SplitMap.laurent_ext
    intro w
    obtain ⟨hl, hr⟩ := pair w
    let g := F.T.τ (Lattice.cocharacter d.η (w 0))
    have hg : g = base K g := by
      apply Point.ext
      apply AlgHom.ext
      intro c
      exact (Algebra.algebraMap_self_apply (g.eval c)).symm
    have hw : (conjugate g).tangent v = (w 0 : K)^2 • v := by
      have hw' := h (w 0)
      rw [localAd, inv_inv] at hw'
      exact hw'
    change ((SplitMap.eval K w).toLinearMap.comp a) x =
      ((SplitMap.eval K w).toLinearMap.comp b) x
    rw [hl, hr, d.etaAt_ground]
    change G.adj g (G.scalarLie K v) x = _
    rw [hg, G.adj_base]
    change G.scalarLie K ((conjugate g).tangent v) x = _
    rw [hw]
    rfl
  obtain ⟨hl, hr⟩ := pair (fun _ => s)
  rw [heq, hr] at hl
  exact hl.symm

end
end CharTwo.AstraSprint

#print axioms CharTwo.AstraSprint.pathHom
#print axioms CharTwo.AstraSprint.line_dilates
#print axioms CharTwo.AstraSprint.lineArc_unit
#print axioms CharTwo.AstraSprint.eta_velocity
