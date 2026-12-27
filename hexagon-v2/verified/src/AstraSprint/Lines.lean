import Extension.Integration
import ExtensionA204.FaceAndDoubleRees
import CharTwo.ScalarArc

/-!
# Integration at every square-zero vector

The polynomial on the conjugates of the corrected cascade line has
coefficients in k[G]. The functions given by the squares of its values
descend along the orbit pullback k[N] → k[G]. Extend evaluation at x
linearly along this injection and conjugate the extension by Frobenius.
On the coefficients this produces the desired polynomial on the line
through x, including its prescribed linear term. No choice of a Levi
representative for x is required.
-/
namespace CharTwo.AstraSprint.Lines
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration CharTwo.ExtensionA204.FaceAndDoubleRees
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A]

/-- A linear extension of evaluation, with a prescribed value also
on every element whose square is in the subalgebra. -/
theorem square_extension {B : Type} [CommRing B] [Algebra K B]
    (j : B →ₐ[K] A) (hj : Function.Injective j) (e : B →ₐ[K] K) :
    ∃ L : A →ₗ[K] K, (∀ a b, j b = a^2 → (L a)^2 = e b) ∧
      ∀ b, L (j b) = e b := by
  obtain ⟨r,hr⟩ := j.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let l := e.toLinearMap.comp r
  let u : A → K := fun a => (square_roots K (l (a^2))).choose
  have hu (a : A) : (u a)^2 = l (a^2) := (square_roots K _).choose_spec
  let L : A →ₗ[K] K :=
    { toFun := u
      map_add' := fun a b => by
        apply frobenius_inj K 2
        simp only [frobenius_def, hu, AffineGroup.add_sq K, map_add]
      map_smul' := fun c a => by
        change u (c • a) = c • u a
        apply frobenius_inj K 2
        simp only [frobenius_def, hu, smul_pow, map_smul] }
  have h (a b) (he : j b = a^2) : (L a)^2 = e b := by
    change (u a)^2 = e b
    rw [hu, ← he]
    exact congrArg e (LinearMap.congr_fun hr b)
  refine ⟨L,h,fun b => ?_⟩
  apply frobenius_inj K 2
  exact (h (j b) (b^2) (map_pow j b 2)).trans (map_pow e b 2)

omit [IsAlgClosed K] [CharP K 2] in
theorem project_polynomial (L : A →ₗ[K] K) (p : A[X]) (i : ℕ) :
    ∃ q : K[X], q.coeff i = L (p.coeff i) ∧
      ∀ t, q.eval t = L (p.eval (algebraMap K A t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha,ha'⟩ := hp
    obtain ⟨b,hb,hb'⟩ := hq
    exact ⟨a+b, by rw [coeff_add, coeff_add, map_add, ha, hb],
      fun t => by rw [eval_add, eval_add, map_add, ha', hb']⟩
  | monomial n a =>
    refine ⟨monomial n (L a), by simp only [coeff_monomial, Finsupp.single_apply]; split <;> simp, ?_⟩
    intro t
    rw [eval_monomial, eval_monomial, ← map_pow, mul_comm a, ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm]

variable [Algebra.FiniteType K A] {G : AffineGroup K A}

abbrev Null (G : AffineGroup K A) := {v : G.lie // G.rsq v = 0}

def scale (x : Null G) (t : K) : Null G := ⟨t • x.val, rsq_smul_zero G t x.property⟩
def tr (x : Null G) (g : G.Point K) : Null G :=
  ⟨localAd g x.val, by rw [localAd_sq, x.property, map_zero]⟩

def line (red : G.Reductive) (x : Null G) (t : K) : G.Point K :=
  (expPoint red (scale x t)).val

theorem line_zero (red : G.Reductive) (x : Null G) : line red x 0 = 1 := by
  have he : scale x 0 = ⟨0, G.local_rsq_zero⟩ := Subtype.ext (zero_smul K x.val)
  rw [line, he, expPoint_zero]

theorem line_translate (red : G.Reductive) (x : Null G) (g : G.Point K) (t : K) :
    line red (tr x g) t = g * line red x t * g⁻¹ := by
  have he : scale (tr x g) t = tr (scale x t) g := Subtype.ext (map_smul (localAd g) t x.val).symm
  rw [line, he]
  exact expPoint_equivariant red g (scale x t)

/-- Each coordinate of E(tx) has square regular as a function of x. -/
theorem line_square (red : G.Reductive) (t : K) (a : A) :
    ∃ b : G.Cone, ∀ x : Null G, coneEval x.val x.property b = ((line red x t).eval a)^2 := by
  by_cases ht : t = 0
  · subst t
    exact ⟨algebraMap K G.Cone ((G.ε a)^2), fun x => by
      rw [line_zero, AlgHom.commutes, Point.one_eval, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply]⟩
  let z := Units.mk0 t ht
  refine ⟨coneDilation G z (frobExpRingHom red (Inversion.restrict G.σ a)), fun x => ?_⟩
  rw [← coneEval_smul]
  exact (frobExpRingHom_eval red (scale x t) (Inversion.restrict G.σ a)).trans (congrArg (fun b : K => b^2)
    (involutionEval_restrict _ _ _))

def velocity (c : G.Arc K) : Null G := ⟨c.tangent, c.tangent_rsq⟩
def pull (red : G.Reductive) (x : Null G) : G.Cone →ₐ[K] A :=
  (G.coneAction red.smooth).orbitAt (coneEval x.val x.property)

omit [IsAlgClosed K] in
theorem pull_apply (red : G.Reductive) (x : Null G) (g : G.Point K) (b : G.Cone) :
    g.eval (pull red x b) = coneEval (tr x g).val (tr x g).property b := by
  rw [pull, AlgebraAction.orbitAt_eval]
  exact (DFunLike.congr_fun (coneEval_translate red.smooth x.val x.property g
    (tr x g).property rfl) b).symm

/-- Choose one polynomial reference line with dense tangent orbit. -/
theorem reference_line (red : G.Reductive) :
    ∃ c : G.Arc K, Function.Injective (pull red (velocity c)) ∧
      (∀ t, line red (velocity c) t = c.specialize t) ∧
      (∀ s t, c.specialize (s+t) = c.specialize s * c.specialize t) := by
  let := red.domain
  obtain ⟨_, ⟨p0⟩⟩ := G.scheme_pair_exists red
  let F := p0.flag red
  obtain ⟨d⟩ := p0.has_data red
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  have hex := hs.lattice hrank.central
  have hp := hs.support.signed.positive
  have hw := (hs.longestRepresentative hrank.central).involutive
  have himp := hs.longest hrank.central
  have hopp := hs.conjugates hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  let q := fr.toRootGroups hs hnod hrank
  let c := correctedArc hex hs.support hp hw q (hs.support.strong q)
  obtain ⟨_, hx, _, o⟩ := (d.orbits red).manuscript rc
  obtain ⟨_, _, hX⟩ := rc.realizes he
  have ht : c.tangent = (p.curve (hs.support.strong p)).tangent := by
    unfold c
    rw [correctedArc_tangent]
    have hsum (u : d.RootGroups) :
        (u.curve (hs.support.strong u)).tangent = ∑ i : d.cascade, (u.member i).minus.vector := by
      rw [← u.tangent_sum (hs.support.strong u), ← Finset.sum_attach d.cascade u.vectors,
        Finset.attach_eq_univ]
      exact Finset.sum_congr rfl fun i _ => u.vectors_eq (d.recursion.subset i.property)
    rw [hsum, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold q
    rw [fr.toRootGroups_member hs hnod hrank hex hw i]
  have heq : velocity c = velocity (p.curve (hs.support.strong p)) := Subtype.ext ht
  have hline : ∀ t, line red (velocity c) t = c.specialize t := by
    rw [heq]
    exact expPoint_line_X fr red rc hs he hnod hrank hex hp hw himp hopp
  refine ⟨c, ?_, hline, fun s t => ?_⟩
  · rw [show velocity c = ⟨rc.X, hx⟩ from Subtype.ext (ht.trans (hX _))]
    exact o.lie.locus_embedding
  · rw [← hline, ← hline, ← hline, heq]
    exact expPoint_line_X_add fr red rc hs he hnod hrank hex hp hw himp hopp s t

open Algebra.TensorProduct in
theorem product_square (red : G.Reductive) (s t : K) (w : A ⊗[K] A) :
    ∃ b : G.Cone, ∀ x : Null G, coneEval x.val x.property b =
      (productMap (line red x s).eval (line red x t).eval w)^2 := by
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨u,hu⟩ := line_square red s a
    obtain ⟨v,hv⟩ := line_square red t b
    exact ⟨u*v, fun x => by rw [map_mul, hu, hv, productMap_apply_tmul, mul_pow]⟩
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v, fun x => by rw [map_add, hu, hv, map_add, AffineGroup.add_sq K]⟩

theorem line_add (red : G.Reductive) (x : Null G) (s t : K) :
    line red x (s+t) = line red x s * line red x t := by
  obtain ⟨c,hi,hc,ha⟩ := reference_line red
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨b,hb⟩ := line_square red (s+t) a
  obtain ⟨u,hu⟩ := product_square red s t (G.Δ a)
  have he : b = u := by
    apply hi
    apply G.separating_of_smooth red.smooth
    intro g
    rw [pull_apply, pull_apply, hb, hu, ← Point.mul_eval, line_translate,
      line_translate, line_translate, hc, hc, hc, ha]
    simp only [mul_assoc, inv_mul_cancel_left]
  apply frobenius_inj K 2
  exact (hb x).symm.trans ((congrArg (coneEval x.val x.property) he).trans (hu x))

theorem regular_with_derivative (red : G.Reductive) (x : Null G) (a : A) :
    ∃ q : K[X], q.coeff 1 = x.val.val.lin a ∧ ∀ t, q.eval t = (line red x t).eval a := by
  let := red.domain
  obtain ⟨c, hi, hc, _⟩ := reference_line red
  obtain ⟨L,hsq,he⟩ := square_extension (pull red (velocity c)) hi (coneEval x.val x.property)
  obtain ⟨q, hq, hq'⟩ := project_polynomial L (c.orbit.family a) 1
  refine ⟨q, ?_, ?_⟩
  · have hj : pull red (velocity c) (G.polyD.restrict (G.linearJet a)) =
        (c.orbit.family a).coeff 1 := by
      change (G.coneAction red.smooth).orbitAt (coneEval c.tangent c.tangent_rsq) _ = _
      rw [← c.coneVelocity_eq_coneEval, c.orbit_cone red.smooth, Arc.coneVelocity_linear]
    rw [hq, ← hj, he, coneEval_poly, G.linearJet_apply, Restricted.atVector_linear]
    rfl
  intro t
  obtain ⟨b,hb⟩ := line_square red t a
  rw [hq']
  apply frobenius_inj K 2
  refine (hsq _ b ?_).trans (hb x)
  apply G.separating_of_smooth red.smooth
  intro g
  rw [pull_apply, hb, line_translate, hc, c.orbit_at, map_pow, ← Point.extend_eval,
    map_mul, map_mul, map_inv, extend_generic, extend_base]
  rfl

/-- Construct the algebra map k[G] → k[t] by polynomial identities. -/
theorem integration_arc (red : G.Reductive) (x : Null G) :
    ∃ c : G.Arc K, c.tangent = x.val ∧ ∀ t, c.specialize t = line red x t := by
  choose P hP ht using regular_with_derivative red x
  let path : G.Point K[X] :=
    ⟨{ toFun := P
       map_one' := Polynomial.funext fun t => by rw [ht,map_one,eval_one]
       map_mul' := fun a b => Polynomial.funext fun t => by rw [ht,map_mul,eval_mul,ht,ht]
       map_zero' := Polynomial.funext fun t => by rw [ht,map_zero,eval_zero]
       map_add' := fun a b => Polynomial.funext fun t => by rw [ht,map_add,eval_add,ht,ht]
       commutes' := fun k => Polynomial.funext fun t => by
         rw [ht,AlgHom.commutes,Algebra.algebraMap_self_apply,Polynomial.algebraMap_eq,eval_C] }⟩
  have hsp (t : K) : Point.specializeAt t path = line red x t := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.specializeAt_eval]
    exact ht a t
  have hinv (t : K) : (Point.specializeAt t path)⁻¹ = Point.specializeAt t path := by
    apply inv_eq_of_mul_eq_one_right
    rw [hsp, ← sq]
    exact (expPoint red (scale x t)).property
  refine ⟨path.toArc ((hsp 0).trans (line_zero red x)) hinv, ?_, hsp⟩
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [Arc.tangent_apply]
  exact hP a

section Tests
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- Evaluation in an arbitrary, possibly nonreduced, test algebra. -/
def atTest (c : G.Arc K) (z : R) : G.Point R := ⟨(aeval z).comp c.family⟩

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem atTest_map (c : G.Arc K) (z : R) (f : R →ₐ[K] S) :
    Point.extend f (atTest c z) = atTest c (f z) := by
  have h : f.comp (aeval z) = aeval (f z) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
  exact Point.ext (AlgHom.ext fun a => DFunLike.congr_fun h (c.family a))

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem atTest_ground (c : G.Arc K) (t : K) : atTest c t = c.specialize t := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  change aeval t (c.family a) = _
  rw [Arc.specialize_eval, Polynomial.coe_aeval_eq_eval]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem test_ext {u v : G.Point R[X]}
    (h : ∀ t : K, Point.extend (Arc.atScalar R t) u = Point.extend (Arc.atScalar R t) v) : u = v := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  apply AddMonoidAlgebra.ext
  ext i
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro L
  obtain ⟨p,hp,hp'⟩ := project_polynomial L (u.eval a) i
  obtain ⟨q,hq,hq'⟩ := project_polynomial L (v.eval a) i
  have he : p = q := by
    apply Polynomial.funext
    intro t
    rw [hp',hq']
    exact congrArg L (congrArg (fun z : G.Point R => z.eval a) (h t))
  rw [map_sub, ← hp, ← hq, he, sub_self]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem test_add (c : G.Arc K) (h : ∀ s t, c.specialize (s+t) = c.specialize s * c.specialize t)
    (r s : R) : atTest c (r+s) = atTest c r * atTest c s := by
  have step (u : R) (hu : ∀ t : K, atTest c (u + algebraMap K R t) =
      atTest c u * atTest c (algebraMap K R t)) (v : R) :
      atTest c (u+v) = atTest c u * atTest c v := by
    have hp : atTest c (C u + X) = atTest c (C u) * atTest c (X : R[X]) := by
      apply test_ext
      intro t
      rw [map_mul, atTest_map, atTest_map, atTest_map, map_add, Arc.atScalar_C,
        Arc.atScalar_eval, eval_X, hu]
    let ev : R[X] →ₐ[K] R := (aeval (R := R) v).restrictScalars K
    have hv : ev X = v := aeval_X _
    have hc : ev (C u) = u := aeval_C _ _
    have H := congrArg (Point.extend ev) hp
    rw [map_mul, atTest_map, atTest_map, atTest_map, map_add, hv, hc] at H
    exact H
  have base_add (a b : K) : atTest c (algebraMap K R a + algebraMap K R b) =
      atTest c (algebraMap K R a) * atTest c (algebraMap K R b) := by
    have eq : atTest c (a+b) = atTest c a * atTest c b := by
      simp only [atTest_ground, h]
    have H := congrArg (Point.extend (Algebra.ofId K R)) eq
    rw [map_mul, atTest_map, atTest_map, atTest_map] at H
    rw [← map_add]
    exact H
  have comm_add (a : K) (u : R) : atTest c (u + algebraMap K R a) =
      atTest c u * atTest c (algebraMap K R a) := by
    have hp : atTest c (X + C (algebraMap K R a)) =
        atTest c (X : R[X]) * atTest c (C (algebraMap K R a)) := by
      apply test_ext
      intro t
      rw [map_mul, atTest_map, atTest_map, atTest_map, map_add, Arc.atScalar_C,
        Arc.atScalar_eval, eval_X, base_add]
    let ev : R[X] →ₐ[K] R := (aeval (R := R) u).restrictScalars K
    have hv : ev X = u := aeval_X _
    have hc : ev (C (algebraMap K R a)) = algebraMap K R a := aeval_C _ _
    have H := congrArg (Point.extend ev) hp
    rw [map_mul, atTest_map, atTest_map, atTest_map, map_add, hv, hc] at H
    exact H
  exact step r (fun a => comm_add a r) s

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem atTest_zero (c : G.Arc K) : atTest c (0 : R) = 1 := by
  have h0 : (0 : R) = Algebra.ofId K R (0 : K) := (map_zero (Algebra.ofId K R)).symm
  rw [h0, ← atTest_map, atTest_ground, c.specialize_zero, map_one]

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem atTest_inv (c : G.Arc K) (z : R) : (atTest c z)⁻¹ = atTest c z := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.inv_eval]
  exact congrArg (aeval z) (c.invariant a)

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem atTest_sq (c : G.Arc K) (z : R) : (atTest c z) ^ 2 = 1 := by
  rw [sq]
  nth_rw 2 [← atTest_inv c z]
  exact mul_inv_cancel _

end Tests

section Endpoints

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem arc_ext {c₁ c₂ : G.Arc K}
    (h : ∀ t : K, c₁.specialize t = c₂.specialize t) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr 1
  apply AlgHom.ext
  intro a
  apply Polynomial.funext
  intro t
  have ht := congrArg (fun g : G.Point K => g.eval a) (h t)
  simpa only [Arc.specialize_eval] using ht

theorem integration_arc_unique (red : G.Reductive) (x : Null G)
    {c₁ c₂ : G.Arc K} (h₁ : ∀ t : K, c₁.specialize t = line red x t)
    (h₂ : ∀ t : K, c₂.specialize t = line red x t) : c₁ = c₂ :=
  arc_ext fun t => (h₁ t).trans (h₂ t).symm

/-- Every square-zero vector `x ∈ N(K)` integrates to a unique involution arc
`c : G.Arc K` specializing to `t ↦ E(t • x)` on `K`-points, with tangent `x`,
inducing a functorial group homomorphism `(R, +) → G(R)` of exponent `2` for
every commutative `K`-algebra `R` (reduced or nonreduced). -/
theorem line_group_scheme_hom (red : G.Reductive) (x : Null G) :
    ∃! c : G.Arc K,
      c.tangent = x.val ∧
      (∀ t : K, c.specialize t = line red x t) ∧
      (∀ (R : Type) [CommRing R] [Algebra K R],
        atTest c (0 : R) = 1 ∧
        (∀ r s : R, atTest c (r + s) = atTest c r * atTest c s) ∧
        (∀ z : R, (atTest c z) ^ 2 = 1)) ∧
      (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
        (f : R →ₐ[K] S) (z : R), Point.extend f (atTest c z) = atTest c (f z)) ∧
      (∀ t : K, atTest c t = c.specialize t) := by
  obtain ⟨c, htan, hsp⟩ := integration_arc red x
  have hadd : ∀ s t : K, c.specialize (s + t) = c.specialize s * c.specialize t := by
    intro s t
    rw [hsp, hsp, hsp]
    exact line_add red x s t
  refine ⟨c, ⟨htan, hsp, fun R _ _ => ⟨atTest_zero c, test_add c hadd, atTest_sq c⟩,
    fun R S _ _ _ _ f z => atTest_map c z f, atTest_ground c⟩, ?_⟩
  rintro c' ⟨_, hsp', _, _, _⟩
  exact arc_ext fun t => (hsp' t).trans (hsp t).symm

/-- Any map `E' : N(K) → I(K)` satisfying the Frobenius-regularity identity
`b(E'(x))² = φ⁻¹(b²)(x)` for all `x ∈ N(K)` and `b ∈ k[I]` equals `expPoint red`. -/
theorem expPoint_unique_of_frob_eq (red : G.Reductive)
    (E' : Null G → {g : G.Point K // g ^ 2 = 1})
    (hfrob : ∀ (x : Null G) (b : G.Involutions),
      (involutionEval (E' x).1 (E' x).2 b) ^ 2 = coneEval x.1 x.2 (frobExpRingHom red b)) :
    ∀ x : Null G, E' x = expPoint red x := by
  intro x
  apply (G.involutionPoints (R := K)).symm.injective
  change involutionEval (E' x).1 (E' x).2 =
    involutionEval (expPoint red x).1 (expPoint red x).2
  apply AlgHom.ext
  intro b
  apply frobenius_inj K 2
  simp only [frobenius_def]
  exact (hfrob x b).trans (frobExpRingHom_eval red x b)

/-- Any `G(K)`-equivariant, Frobenius-regular map `E' : N(K) → I(K)` agreeing with
`expPoint red` at a single dense-orbit point (`Function.Injective (pull red x₀)`)
equals `expPoint red` everywhere on `N(K)`. -/
theorem expPoint_unique_of_frob_regular (red : G.Reductive)
    (E' : Null G → {g : G.Point K // g ^ 2 = 1})
    (heq : ∀ (g : G.Point K) (x : Null G), (E' (tr x g)).1 = g * (E' x).1 * g⁻¹)
    (hfrob : ∀ b : G.Involutions, ∃ f : G.Cone,
      ∀ x : Null G, coneEval x.1 x.2 f = (involutionEval (E' x).1 (E' x).2 b) ^ 2)
    {x₀ : Null G} (hd : Function.Injective (pull red x₀))
    (h0 : E' x₀ = expPoint red x₀) :
    ∀ x : Null G, E' x = expPoint red x := by
  apply expPoint_unique_of_frob_eq red E'
  intro x b
  obtain ⟨f, hf⟩ := hfrob b
  have hfeq : f = frobExpRingHom red b := by
    apply hd
    apply G.separating_of_smooth red.smooth
    intro g
    rw [pull_apply, pull_apply, hf, frobExpRingHom_eval red]
    have hpt : E' (tr x₀ g) = expPoint red (tr x₀ g) :=
      Subtype.ext ((heq g x₀).trans (by
        rw [congrArg Subtype.val h0]
        exact (expPoint_equivariant red g x₀).symm))
    rw [hpt]
  rw [← hf, hfeq]

/-- Uniqueness on the dense open orbit (and globally under Frobenius regularity):
there exists a dense-orbit point `x₀` (`Function.Injective (pull red x₀)`) such that
any `G(K)`-equivariant map `E' : N(K) → I(K)` integrating the line through `x₀` by an
arc `c' : G.Arc K` with `c'.tangent = x₀.val` agrees with `expPoint red` on the entire
dense orbit `G · x₀` (and everywhere on `N(K)` if Frobenius-regular). -/
theorem expPoint_unique_on_dense_orbit (red : G.Reductive) :
    ∃ x₀ : Null G, Function.Injective (pull red x₀) ∧
      ∀ (E' : Null G → {g : G.Point K // g ^ 2 = 1}),
        (∀ (g : G.Point K) (x : Null G), (E' (tr x g)).1 = g * (E' x).1 * g⁻¹) →
        (∃ c' : G.Arc K, c'.tangent = x₀.val ∧ ∀ t : K, c'.specialize t = (E' (scale x₀ t)).1) →
        (∀ g : G.Point K, E' (tr x₀ g) = expPoint red (tr x₀ g)) ∧
        ((∀ b : G.Involutions, ∃ f : G.Cone,
            ∀ x : Null G, coneEval x.1 x.2 f = (involutionEval (E' x).1 (E' x).2 b) ^ 2) →
          ∀ x : Null G, E' x = expPoint red x) := by
  let := red.domain
  obtain ⟨_, ⟨p0⟩⟩ := G.scheme_pair_exists red
  let F := p0.flag red
  obtain ⟨d⟩ := p0.has_data red
  obtain ⟨hrank, hnod⟩ := root_structure K G red F d
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨p, hs, he⟩ := rc.extend red
  have hex := hs.lattice hrank.central
  have hp := hs.support.signed.positive
  have hw := (hs.longestRepresentative hrank.central).involutive
  have himp := hs.longest hrank.central
  have hopp := hs.conjugates hrank.central
  let fr := buildNCompatFrame p hs hnod hrank himp
  let q := fr.toRootGroups hs hnod hrank
  let c := correctedArc hex hs.support hp hw q (hs.support.strong q)
  obtain ⟨_, hx, _, o⟩ := (d.orbits red).manuscript rc
  obtain ⟨_, _, hX⟩ := rc.realizes he
  have ht : c.tangent = (p.curve (hs.support.strong p)).tangent := by
    unfold c
    rw [correctedArc_tangent]
    have hsum (u : d.RootGroups) :
        (u.curve (hs.support.strong u)).tangent = ∑ i : d.cascade, (u.member i).minus.vector := by
      rw [← u.tangent_sum (hs.support.strong u), ← Finset.sum_attach d.cascade u.vectors,
        Finset.attach_eq_univ]
      exact Finset.sum_congr rfl fun i _ => u.vectors_eq (d.recursion.subset i.property)
    rw [hsum, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold q
    rw [fr.toRootGroups_member hs hnod hrank hex hw i]
  have hd : Function.Injective (pull red (velocity c)) := by
    rw [show velocity c = ⟨rc.X, hx⟩ from Subtype.ext (ht.trans (hX _))]
    exact o.lie.locus_embedding
  have hline : ∀ t, line red (velocity c) t = c.specialize t := by
    rw [show velocity c = velocity (p.curve (hs.support.strong p)) from Subtype.ext ht]
    exact expPoint_line_X fr red rc hs he hnod hrank hex hp hw himp hopp
  refine ⟨velocity c, hd, fun E' heq ⟨c', htan, hsp⟩ => ?_⟩
  have hfix : ∀ h : G.Point K,
      localAd h (p.curve (hs.support.strong p)).tangent =
        (p.curve (hs.support.strong p)).tangent →
      ∀ t : K, h * c'.specialize t * h⁻¹ = c'.specialize t := by
    intro h hh t
    rw [hsp t, ← heq h (scale (velocity c) t)]
    have htr : tr (scale (velocity c) t) h = scale (velocity c) t := by
      apply Subtype.ext
      change localAd h (t • c.tangent) = t • c.tangent
      rw [map_smul, ht, hh]
    rw [htr]
  have hdil : c'.Dilates d := by
    intro z t
    let g := F.T.τ (Lattice.cocharacter d.η z)
    have hsc : localAd g⁻¹ c.tangent = (z : K) ^ 2 • c.tangent := by
      have h1 := (correctedArc_dilates hex hs.support hp hw q (hs.support.strong q)).scales z
      change (conjugate g).tangent c.tangent = (z : K) ^ 2 • c.tangent at h1
      simpa only [localAd, inv_inv] using h1
    have htr : tr (scale (velocity c) t) g⁻¹ = scale (velocity c) ((z : K) ^ 2 * t) := by
      apply Subtype.ext
      change localAd g⁻¹ (t • c.tangent) = ((z : K) ^ 2 * t) • c.tangent
      rw [map_smul, hsc, smul_smul, mul_comm]
    have hact := heq g⁻¹ (scale (velocity c) t)
    rw [inv_inv, htr, ← hsp, ← hsp] at hact
    exact hact.symm
  have huniq : ∀ t : K, c'.specialize t = c.specialize t :=
    expPoint_unique_on_open_orbit fr red rc hs he hnod hrank hex hp hw himp hopp
      c' (htan.trans ht) hfix hdil
  have h1 : scale (velocity c) 1 = velocity c := Subtype.ext (one_smul K c.tangent)
  have h0 : E' (velocity c) = expPoint red (velocity c) := by
    apply Subtype.ext
    have h := huniq 1
    rw [hsp 1, ← hline 1, line, h1] at h
    exact h
  refine ⟨fun g => Subtype.ext ((heq g (velocity c)).trans (by
      rw [congrArg Subtype.val h0]
      exact (expPoint_equivariant red g (velocity c)).symm)),
    fun hfrob => expPoint_unique_of_frob_regular red E' heq hfrob hd h0⟩

/-- Global uniqueness of `expPoint`: any `G(K)`-equivariant, Frobenius-regular map
`E' : N(K) → I(K)` that integrates every line `t ↦ E'(t • x)` by an involution arc
with derivative `x` equals `expPoint red` everywhere on `N(K)`. -/
theorem expPoint_unique_of_arcs_and_frob_regular (red : G.Reductive)
    (E' : Null G → {g : G.Point K // g ^ 2 = 1})
    (heq : ∀ (g : G.Point K) (x : Null G), (E' (tr x g)).1 = g * (E' x).1 * g⁻¹)
    (harcs : ∀ x : Null G, ∃ c' : G.Arc K,
      c'.tangent = x.val ∧ ∀ t : K, c'.specialize t = (E' (scale x t)).1)
    (hfrob : ∀ b : G.Involutions, ∃ f : G.Cone,
      ∀ x : Null G, coneEval x.1 x.2 f = (involutionEval (E' x).1 (E' x).2 b) ^ 2) :
    ∀ x : Null G, E' x = expPoint red x := by
  obtain ⟨x₀, _, huniq⟩ := expPoint_unique_on_dense_orbit red
  exact (huniq E' heq (harcs x₀)).2 hfrob

end Endpoints

#print axioms line_add
#print axioms integration_arc
#print axioms test_add
#print axioms line_group_scheme_hom
#print axioms expPoint_unique_of_frob_eq
#print axioms expPoint_unique_of_frob_regular
#print axioms expPoint_unique_on_dense_orbit
#print axioms expPoint_unique_of_arcs_and_frob_regular

end
end CharTwo.AstraSprint.Lines
