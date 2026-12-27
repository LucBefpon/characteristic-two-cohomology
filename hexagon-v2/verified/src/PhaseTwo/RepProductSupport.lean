import PhaseTwo.RepProductDense

/-!
# Closure support under changes of representatives
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup CharTwo.Local CharTwo.ExtensionA204.FaceAndDoubleRees
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration _root_.PhaseTwo.Orbit _root_.PhaseTwo.Span
open CharTwo.AffineGroup.AlgebraAction
variable {Q : AffineGroup K B} [Algebra.FiniteType K B]
    {n : ℕ} {x : Null G} {z : Null Q}
    {u : Coord z.property →ₐ[K] K} {v : Coord x.property →ₐ[K] K}
open MvPolynomial

theorem closure_linear (red : G.Reductive)
    (L : G.lie →ₗ[K] G.lie) (h : ∀ g : G.Point K,
      L (localAd g x.val) ∈ _root_.PhaseTwo.Span.closure x)
    {b : G.lie} (hb : b ∈ _root_.PhaseTwo.Span.closure x) :
    L b ∈ _root_.PhaseTwo.Span.closure x := by
  let f : G.Q →ₐ[K] G.Q :=
    aeval (fun i => G.model.linear ((G.lieBasis.coord i).comp L))
  have he (t : G.lie) : (G.model.atVector t).comp f = G.model.atVector (L t) := by
    apply MvPolynomial.algHom_ext
    intro i
    unfold f
    rw [AlgHom.comp_apply,aeval_X,G.model.atVector_linear,G.model.atVector_X]
    rfl
  intro p hp
  rw [← he]
  apply hb
  rw [lie_zero red]
  intro g
  change ((G.model.atVector (localAd g x.val)).comp f) p = _
  rw [he]
  exact h g p hp

theorem closure_action (red : G.Reductive) (c : K) (l : G.Point K)
    {b : G.lie} (hb : b ∈ _root_.PhaseTwo.Span.closure x) :
    c • localAd l b ∈ _root_.PhaseTwo.Span.closure x := by
  refine closure_linear red (c • localAd l) ?_ hb
  intro g
  rw [LinearMap.smul_apply,← localAd_mul]
  intro p hp
  rw [← lieLine_eval,lieLine_zero red x (l*g) hp,Polynomial.eval_zero]

theorem closure_supported (red : G.Reductive) {J : Subgroup (G.Point K)}
    (hJ : ∀ y ∈ subgroupLie J, G.rsq y = 0 → y ∈ _root_.PhaseTwo.Span.closure x)
    {b : G.lie} (hb : G.rsq b = 0) {l : G.Point K} (hl : localAd l b ∈ subgroupLie J) :
    b ∈ _root_.PhaseTwo.Span.closure x := by
  have h := hJ _ hl (by rw [localAd_sq,hb,map_zero])
  have h' := closure_action red 1 l⁻¹ h
  rwa [one_smul,← localAd_mul,inv_mul_cancel,localAd_one] at h'

variable {W : Q.Flag} {U : Set (Q.Point K)}

def UpperDense (W : Q.Flag) (U : Set (Q.Point K)) : Prop :=
  ∀ a : B, (∀ g ∈ U, g.eval a = 0) → ∀ g ∈ W.plus, g.eval a = 0

def MarkFamily (U : Set (Q.Point K)) (z : Null Q) : Set (Q.Cone →ₐ[K] K) :=
  {y | ∃ l ∈ U, y = coneEval (tr z l).val (tr z l).property}

omit [IsAlgClosed K] in
theorem upper_test (s : Q.Smooth) (hd : BorelDenseAt s W z.property)
    (hU : UpperDense W U) (b : Q.Cone)
    (hb : ∀ t ∈ MarkFamily U z, t b = 0) : quotient z.property b = 0 := by
  apply (quotient_orbit_iff s _ _).mpr
  apply hd
  intro l hl t ht
  apply hU _ _ _ (W.plus.mul_mem (W.plus.inv_mem hl.1) (W.plus.inv_mem (W.torus_plus ht)))
  intro q hq
  rw [orbitAt_eval,← AlgHom.comp_apply,← coneEval_translate s _ z.property _ (tr z q).property rfl]
  exact hb _ ⟨q,hq,rfl⟩

theorem chart_inside_family (s : Q.Smooth) (hd : BorelDenseAt s W z.property)
    (hU : UpperDense W U) {ψ : G.Cone →ₐ[K] coneProd Q n}
    (hc : ∀ c : coneProd Q n →ₐ[K] K, c.comp (IsScalarTower.toAlgHom K Q.Cone _) ∈ MarkFamily U z →
      ∃ v ∈ _root_.PhaseTwo.Span.closure x, (c.comp ψ).comp G.polyD.restrict = G.model.atVector v) :
    ChartInside x z ψ := by
  intro b hb
  apply product_test (upper_test s hd hU)
  intro c hc'
  obtain ⟨v,hv,he⟩ := hc c hc'
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective b
  change ((c.comp ψ).comp G.polyD.restrict) p = 0
  rw [he]
  exact hv p hb


end PhaseTwo.Rep
