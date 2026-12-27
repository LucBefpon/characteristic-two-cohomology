import CharTwo.CentralRoots
import CharTwo.CentralInvariants
import CharTwo.DirectA
import CharTwo.RationalPullback
import CharTwo.VertexOrbitInvariantRing

/-!
# Proposition `prop:centralimages` (Central descent for `H`, `FirstExt`, and `T`)

For any central isogeny `π : L → G` between connected reductive affine groups over an
algebraically closed field `K` of characteristic two (allowing arbitrary finite central
diagonalizable scheme kernels `C = ker π`, including nonreduced ones such as `μ_2` or
`μ_{2^a}`), pullback along `π` induces injective `K`-algebra homomorphisms
- `π.pullT : G.T →ₐ[K] L.T`,
- `π.pullExt : G.FirstExt →ₐ[K] L.FirstExt`,
- `π.pullH : G.H →ₐ[K] L.H`,

whose images coincide with the scheme-theoretic `C^{(1)}`-invariants for the Frobenius-factored
actions (equivalently, after inverse Frobenius twist, the scheme-theoretic `C`-invariants of
`T_L^{(-1)}`, `FirstExt_L^{(-1)}`, and `H_L^{(-1)}`).
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B C D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra K D]

/-- Pointwise equivariance on `K`-points upgrades to scheme-theoretic equivariance
whenever `K`-points separate regular functions. -/
theorem AlgebraAction.equivariant_of_points {L : AffineGroup K A} (hd : L.separating)
    {X : L.AlgebraAction C} {Y : L.AlgebraAction D} {f : C →ₐ[K] D}
    (hp : ∀ (g : L.Point K) (x : C), Y.act g (f x) = f (X.act g x)) :
    X.Equivariant Y f := by
  apply AlgebraAction.equivariant_iff.mpr
  intro c
  apply hd.specialize_ext
  intro g
  refine (hp g c).trans ?_
  change f (specialize C g (X.ρ c)) =
    specialize D g (Algebra.TensorProduct.map f (AlgHom.id K A) (X.ρ c))
  generalize X.ρ c = t
  induction t using TensorProduct.inductionOn with
  | add s r hs hr => rw [map_add, map_add, hs, hr, map_add, map_add]
  | tmul x a => rw [specialize_simple, map_smul, Algebra.TensorProduct.map_tmul, specialize_simple]; rfl

private theorem involution_stabilizer_iff [CharP K 2] [IsAlgClosed K] {M : Type}
    [CommRing M] [Algebra K M] [Algebra.FiniteType K M]
    {H : AffineGroup K M} (red : H.Reductive) {F : H.Flag} {d : F.Data}
    {n : H.Point K} {hn : n ^ 2 = 1} {x : H.lie} {hx : H.rsq x = 0}
    (h : d.OrbitOnExt red n hn x hx) (g : H.Point K) :
    g ∈ (H.involutionAction red.smooth).stabilizer (involutionEval n hn) ↔ g * n * g⁻¹ = n := by
  let X := H.involutionAction red.smooth
  let y := involutionEval n hn
  have hinv_iff : g⁻¹ ∈ X.stabilizer y ↔ g * n * g⁻¹ = n := by
    rw [AlgebraAction.mem_stabilizer]
    constructor
    · intro hg
      apply Point.ext
      apply AlgHom.ext
      intro a
      have h1 := DFunLike.congr_fun (h.conjugation K g) a
      have h0 := DFunLike.congr_fun (h.conjugation K 1) a
      simp only [AlgHom.comp_apply] at h1 h0
      rw [X.orbitAt_eval y g] at h1
      rw [X.orbitAt_eval y 1, inv_one, X.act_one, AlgHom.id_apply, one_mul, mul_one] at h0
      have hyeq : y (X.act g⁻¹ (Inversion.restrict H.σ a)) = y (Inversion.restrict H.σ a) :=
        DFunLike.congr_fun hg (Inversion.restrict H.σ a)
      change (g * base K n * g⁻¹).eval a = (base K n).eval a
      rw [← h1, hyeq, h0]
    · intro hgn
      apply AlgHom.ext
      intro w
      obtain ⟨a, rfl⟩ := Inversion.restrict_surjective H.σ w
      have h1 := DFunLike.congr_fun (h.conjugation K g) a
      have h0 := DFunLike.congr_fun (h.conjugation K 1) a
      simp only [AlgHom.comp_apply] at h1 h0
      rw [X.orbitAt_eval y g] at h1
      rw [X.orbitAt_eval y 1, inv_one, X.act_one, AlgHom.id_apply, one_mul, mul_one] at h0
      change y (X.act g⁻¹ (Inversion.restrict H.σ a)) = y (Inversion.restrict H.σ a)
      rw [h1, h0]
      exact congrArg (fun p : H.Point K => p.eval a) hgn
  constructor
  · intro hg
    exact hinv_iff.mp ((X.stabilizer y).inv_mem hg)
  · intro hgn
    have := hinv_iff.mpr hgn
    simpa using (X.stabilizer y).inv_mem this

private theorem cone_stabilizer_iff [CharP K 2] [IsAlgClosed K] {M : Type}
    [CommRing M] [Algebra K M] [Algebra.FiniteType K M]
    {H : AffineGroup K M} (red : H.Reductive) {F : H.Flag} {d : F.Data}
    {n : H.Point K} {hn : n ^ 2 = 1} {x : H.lie} {hx : H.rsq x = 0}
    (h : d.OrbitOnExt red n hn x hx) (g : H.Point K) :
    g ∈ (H.coneAction red.smooth).stabilizer (coneEval x hx) ↔ localAd g x = x := by
  let X := H.coneAction red.smooth
  let y := coneEval x hx
  have hscalar (u : H.Point K) :
      H.adj (base K u⁻¹) (H.scalarLie K x) = H.scalarLie K (localAd u x) := by
    rw [adj_base]
    rfl
  have hinv_iff : g⁻¹ ∈ X.stabilizer y ↔ localAd g x = x := by
    rw [AlgebraAction.mem_stabilizer]
    constructor
    · intro hg
      have h1 := h.adjoint K g
      have h0 := h.adjoint K 1
      have hcomp : (g.eval.comp (X.orbitAt y)).comp H.polyD.restrict =
          ((1 : H.Point K).eval.comp (X.orbitAt y)).comp H.polyD.restrict := by
        apply AlgHom.ext
        intro q
        simp only [AlgHom.comp_apply, X.orbitAt_eval y g, X.orbitAt_eval y 1, inv_one, X.act_one]
        exact DFunLike.congr_fun hg (H.polyD.restrict q)
      rw [hcomp, h0, inv_one, adj_one] at h1
      have heq : H.scalarLie K (localAd g x) = H.scalarLie K x := by
        rw [← hscalar g]
        exact h1.symm
      apply Subtype.ext
      apply Dual.ext
      intro a
      exact LinearMap.congr_fun heq a
    · intro hgx
      apply AlgHom.ext
      intro w
      obtain ⟨q, rfl⟩ := H.polyD.restrict_surjective w
      have hvec : H.vector ((g.eval.comp (X.orbitAt y)).comp H.polyD.restrict) =
          H.vector (((1 : H.Point K).eval.comp (X.orbitAt y)).comp H.polyD.restrict) := by
        rw [h.adjoint K g, h.adjoint K 1, inv_one, adj_one]
        change H.adj (base K g⁻¹) (H.scalarLie K x) = H.scalarLie K x
        rw [hscalar g, hgx]
      have halg := H.vector_injective hvec
      have hq := DFunLike.congr_fun halg q
      simp only [AlgHom.comp_apply, X.orbitAt_eval y g, X.orbitAt_eval y 1, inv_one, X.act_one] at hq
      exact hq
  constructor
  · intro hg
    exact hinv_iff.mp ((X.stabilizer y).inv_mem hg)
  · intro hgx
    have := hinv_iff.mpr hgx
    simpa using (X.stabilizer y).inv_mem this

private theorem pull_rightPull [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {L : AffineGroup K A} {G : AffineGroup K B} (sL : L.Smooth) (π : L.Hom G)
    (g : L.Point K) (b : B) :
    π.pull (G.rightPull (π.point g) b) = L.rightPull g (π.pull b) := by
  apply L.separating_of_smooth sL
  intro z
  have hzG : (π.point z).eval (G.rightPull (π.point g) b) = (π.point z * π.point g).eval b := by
    change (Point.extend (π.point z).eval (G.generic * base B (π.point g))).eval b = _
    rw [map_mul, extend_generic, extend_base]
    rfl
  have hzL : z.eval (L.rightPull g (π.pull b)) = (z * g).eval (π.pull b) := by
    change (Point.extend z.eval (L.generic * base A g)).eval (π.pull b) = _
    rw [map_mul, extend_generic, extend_base]
    rfl
  rw [← Hom.point_eval π z, hzG, hzL, ← map_mul, Hom.point_eval]

section CentralDescentImages
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
variable {L : AffineGroup K A} {G : AffineGroup K B} {π : L.Hom G} (hπ : CentralIsogeny π)
include hπ

namespace CentralIsogeny

omit [Algebra.FiniteType K B] in
/-- Lifting centralizer membership for an involution across a central isogeny. -/
theorem stabilizer_involution_lift (redL : L.Reductive) {n : L.Point K} (hn : n ^ 2 = 1)
    {g : L.Point K} (hg : π.point g * π.point n * (π.point g)⁻¹ = π.point n) :
    g * n * g⁻¹ = n := by
  let c : L.Point K := g * n * g⁻¹ * n⁻¹
  have hker : π.point c = 1 := by
    simp only [c, map_mul, map_inv, hg, mul_inv_cancel]
  have hcent : c ∈ Subgroup.center (L.Point K) := hπ.central K c hker
  have hsq_g : (g * n * g⁻¹) ^ 2 = 1 := by
    calc
      (g * n * g⁻¹) ^ 2 = g * (n ^ 2) * g⁻¹ := by
        rw [sq, sq]
        simp only [mul_assoc, inv_mul_cancel_left]
      _ = 1 := by rw [hn, mul_one, mul_inv_cancel]
  have hc_mul : c * n = g * n * g⁻¹ := by simp [c, mul_assoc]
  have hsq_c : c ^ 2 = 1 := by
    have h1 : (c * n) ^ 2 = c ^ 2 * n ^ 2 := by
      rw [sq, sq, sq]
      calc
        c * n * (c * n) = c * (n * c) * n := by simp only [mul_assoc]
        _ = c * (c * n) * n := by rw [Subgroup.mem_center_iff.mp hcent n]
        _ = c * c * (n * n) := by simp only [mul_assoc]
    rw [hc_mul, hsq_g, hn, mul_one] at h1
    exact h1.symm
  have hc1 : c = 1 := center_involution_eq_one redL hcent hsq_c
  rw [← hc_mul, hc1, one_mul]

omit [Algebra.FiniteType K B] in
/-- Lifting adjoint stabilizer membership for a `2`-nilpotent Lie element across a central isogeny. -/
theorem stabilizer_nilpotent_lift (redL : L.Reductive) {x : L.lie} (hx : L.rsq x = 0)
    {g : L.Point K} (hg : localAd (π.point g) (π.tangent x) = π.tangent x) :
    localAd g x = x := by
  let z : L.lie := localAd g x - x
  have hz_ker : π.tangent z = 0 := by
    rw [map_sub, ← π.tangent_localAd redL.smooth, hg, sub_self]
  have hadd : x + z = localAd g x := add_sub_cancel x (localAd g x)
  have hsq_add : L.rsq (x + z) = 0 := by
    rw [hadd, localAd_sq, hx, map_zero]
  rw [hπ.tangent_ker_rsq_add hz_ker x, hx, zero_add] at hsq_add
  have hz0 : z = 0 := hπ.tangent_ker_rsq_zero redL hz_ker hsq_add
  exact sub_eq_zero.mp hz0

omit hπ in
/-- Orbit pullback comparison for the involution variety along `π`. -/
private theorem orbitAt_involution_comm (redL : L.Reductive) (redG : G.Reductive)
    {FL : L.Flag} {dL : FL.Data} {FG : G.Flag} {dG : FG.Data}
    {nL : L.Point K} {hnL : nL ^ 2 = 1} {xL : L.lie} {hxL : L.rsq xL = 0}
    {nG : G.Point K} {hnG : nG ^ 2 = 1} {xG : G.lie} {hxG : G.rsq xG = 0}
    (hL : dL.OrbitOnExt redL nL hnL xL hxL) (hG : dG.OrbitOnExt redG nG hnG xG hxG)
    (hn : nG = π.point nL) (w : G.Involutions) :
    (L.involutionAction redL.smooth).orbitAt (involutionEval nL hnL) (π.pullI w) =
      π.pull ((G.involutionAction redG.smooth).orbitAt (involutionEval nG hnG) w) := by
  obtain ⟨b, rfl⟩ := Inversion.restrict_surjective G.σ w
  apply L.separating_of_smooth redL.smooth
  intro g
  have h1 := DFunLike.congr_fun (hL.conjugation K g) (π.pull b)
  have h2 := DFunLike.congr_fun (hG.conjugation K (π.point g)) b
  simp only [AlgHom.comp_apply] at h1 h2
  rw [Hom.pullI_restrict, h1, ← Hom.point_eval π g, h2]
  change (g * nL * g⁻¹).eval (π.pull b) = (π.point g * nG * (π.point g)⁻¹).eval b
  rw [← Hom.point_eval, map_mul, map_mul, map_inv, hn]

omit hπ in
/-- Orbit pullback comparison for the restricted nullcone along `π`. -/
private theorem orbitAt_cone_comm (redL : L.Reductive) (redG : G.Reductive)
    {FL : L.Flag} {dL : FL.Data} {FG : G.Flag} {dG : FG.Data}
    {nL : L.Point K} {hnL : nL ^ 2 = 1} {xL : L.lie} {hxL : L.rsq xL = 0}
    {nG : G.Point K} {hnG : nG ^ 2 = 1} {xG : G.lie} {hxG : G.rsq xG = 0}
    (hL : dL.OrbitOnExt redL nL hnL xL hxL) (hG : dG.OrbitOnExt redG nG hnG xG hxG)
    (hx : xG = π.tangent xL) (w : G.Cone) :
    (L.coneAction redL.smooth).orbitAt (coneEval xL hxL) (π.pullN w) =
      π.pull ((G.coneAction redG.smooth).orbitAt (coneEval xG hxG) w) := by
  obtain ⟨q, rfl⟩ := G.polyD.restrict_surjective w
  apply L.separating_of_smooth redL.smooth
  intro g
  let p₁ : G.Q →ₐ[K] K :=
    ((g.eval.comp ((L.coneAction redL.smooth).orbitAt (coneEval xL hxL))).comp
      L.polyD.restrict).comp π.pullQ
  let p₂ : G.Q →ₐ[K] K :=
    ((π.point g).eval.comp ((G.coneAction redG.smooth).orbitAt (coneEval xG hxG))).comp
      G.polyD.restrict
  have hp : p₁ = p₂ := by
    apply G.vector_injective
    simp only [p₁, p₂, Hom.vector_pull, hL.adjoint K g, hG.adjoint K (π.point g), Hom.adj_pull,
      map_inv]
    congr 1
    apply LinearMap.ext
    intro b
    change xL.val.lin (π.pull b) = xG.val.lin b
    rw [hx]
    rfl
  have hq := DFunLike.congr_fun hp q
  simpa only [p₁, p₂, AlgHom.comp_apply, Hom.pullN_restrict, Hom.point_eval] using hq

/-- Central descent for Tate cohomology (untwisted form): `π.pullT` is injective and its
untwist has image equal to the scheme-theoretic `ker π`-invariants of `T_L^{(-1)}`. -/
theorem pullT_injective_and_untwist_range (redL : L.Reductive) (redG : G.Reductive) :
    Function.Injective π.pullT ∧
    (Untwist.extend π.pullT).range = π.kernelFixed (L.tateUntwist redL.smooth) := by
  have : IsDomain A := redL.domain
  have : CharP A 2 := L.coordinate_char
  obtain ⟨FL⟩ := flag_existence K L redL
  let FG := hπ.pushFlag redL redG FL
  obtain ⟨dL⟩ := FL.data_exists redL
  obtain ⟨dG⟩ := FG.data_exists redG
  obtain ⟨rL⟩ := (dL.orbits redL).existence
  let rG := hπ.pushCascade redL redG dL dG rL
  obtain ⟨hnL, hxL, _, hL⟩ := (dL.orbits redL).manuscript rL
  obtain ⟨hnG, hxG, _, hG⟩ := (dG.orbits redG).manuscript rG
  let XL := L.involutionAction redL.smooth
  let XG := G.involutionAction redG.smooth
  let yL := involutionEval rL.n hnL
  let yG := involutionEval rG.n hnG
  let φL : Untwist K L.T →ₐ[K] A := XL.orbitRoot yL redL.tateEvaluation.toAlgHom redL.smooth
  let φG : Untwist K G.T →ₐ[K] B := XG.orbitRoot yG redG.tateEvaluation.toAlgHom redG.smooth
  have hcomm (x : Untwist K G.T) : φL (Untwist.extend π.pullT x) = π.pull (φG x) := by
    apply frobenius_inj A 2
    change φL (Untwist.extend π.pullT x) ^ 2 = (π.pull (φG x)) ^ 2
    rw [← map_pow π.pull, XL.orbitRoot_sq yL _ redL.smooth, XG.orbitRoot_sq yG _ redG.smooth,
      AlgebraAction.pullOrbit_apply, AlgebraAction.pullOrbit_apply]
    change XL.orbitAt yL (redL.tateEvaluation (π.pullT (Untwist.val x))).val =
      π.pull (XG.orbitAt yG (redG.tateEvaluation (Untwist.val x)).val)
    have hnat := (Direct.natural redL redG π (Direct.maps redL) (Direct.maps redG)).tate (Untwist.val x)
    change redL.tateEvaluation (π.pullT (Untwist.val x)) =
      π.pullIFirst redL.smooth redG.smooth (redG.tateEvaluation (Untwist.val x)) at hnat
    rw [hnat]
    exact orbitAt_involution_comm redL redG hL hG (hπ.pushCascade_n redL redG dL dG rL) _
  have hφL_inj : Function.Injective φL := XL.orbitRoot_injective yL _ redL.smooth hL.group.algebra_embedding
  have hφG_inj : Function.Injective φG := XG.orbitRoot_injective yG _ redG.smooth hG.group.algebra_embedding
  have hinj : Function.Injective π.pullT := by
    intro u v huv
    apply (Untwist.of K G.T).injective
    apply hφG_inj
    apply hπ.pull_injective
    rw [← hcomm, ← hcomm]
    exact congrArg φL (congrArg (Untwist.of K L.T) huv)
  -- Equivariance of `φL` from `L.tateUntwist redL.smooth` to `L.leftRegular`.
  obtain ⟨X₁, hX₁_eq, hX₁_iso⟩ := ((Direct.comparison redL).comparison (Direct.maps redL)).tate
  have htate_eq : L.tateAction.Equivariant XL (XL.firstInvariants.val.comp redL.tateEvaluation.toAlgHom) :=
    fun {R} _ _ p g => by
      rw [← AlgHom.comp_assoc, hX₁_eq p g]
      exact hX₁_iso.forward (p.comp XL.firstInvariants.val) g
  have hφL_eq : (L.tateUntwist redL.smooth).Equivariant L.leftRegular φL := by
    apply AlgebraAction.equivariant_of_points (L.separating_of_smooth redL.smooth)
    intro g x
    have hreg : L.leftRegular.act g (φL x) = L.regularL g (φL x) := by
      rw [← AlgebraAction.act_rep, L.leftRegular_points]
    rw [hreg]
    exact (XL.orbitRoot_act yL redL.tateEvaluation.toAlgHom redL.smooth L.tateAction
      (L.tate_factors redL.smooth) htate_eq g x).symm
  -- Range equality: `≤` from `Over.untwist`, `≥` from `kernelFixed_leftRegular` + stabilizer lifting.
  refine ⟨hinj, le_antisymm ?_ ?_⟩
  · exact π.range_le_kernelFixed
      (AlgebraAction.Over.untwist π.tate_over redL.smooth redG.smooth
        (L.tate_factors redL.smooth) (G.tate_factors redG.smooth))
  · intro y hy
    have hφy_fixed : φL y ∈ π.kernelFixed L.leftRegular :=
      (π.mem_kernelFixed_of_injective hφL_inj hφL_eq y).mp hy
    rw [hπ.kernelFixed_leftRegular] at hφy_fixed
    obtain ⟨b, hb⟩ := hφy_fixed
    change π.pull b = φL y at hb
    have hb_inv : b ∈ G.rightInvariants (XG.stabilizer yG) := by
      intro h hh
      obtain ⟨g, rfl⟩ := hπ.point_surjective h
      have hgnG : π.point g * rG.n * (π.point g)⁻¹ = rG.n :=
        (involution_stabilizer_iff redG hG (π.point g)).mp hh
      rw [hπ.pushCascade_n redL redG dL dG rL] at hgnG
      have hgnL : g * rL.n * g⁻¹ = rL.n := hπ.stabilizer_involution_lift redL hnL hgnG
      have hgL : g ∈ XL.stabilizer yL := (involution_stabilizer_iff redL hL g).mpr hgnL
      have hφy_inv : φL y ∈ L.rightInvariants (XL.stabilizer yL) :=
        XL.orbitRoot_invariant yL _ redL.smooth y
      apply hπ.pull_injective
      rw [pull_rightPull redL.smooth π g b, hb]
      exact hφy_inv g hgL
    have hb_red : b ∈ XG.reducedRight yG := by
      rw [hG.group.right_eq]
      exact hb_inv
    let sqG := hG.group.squareRoot redG.smooth
    let x : Untwist K G.T := sqG.symm ⟨b, hb_red⟩
    have hφGx : φG x = b := by
      have : IsDomain B := redG.domain
      have : CharP B 2 := G.coordinate_char
      apply frobenius_inj B 2
      change φG x ^ 2 = b ^ 2
      rw [XG.orbitRoot_sq yG _ redG.smooth]
      have hsq := hG.group.squareRoot_sq redG.smooth x
      rw [AlgEquiv.apply_symm_apply] at hsq
      exact hsq.symm
    refine ⟨x, hφL_inj ?_⟩
    change φL (Untwist.extend π.pullT x) = φL y
    rw [hcomm x, hφGx, hb]

/-- Central descent for `FirstExt` (untwisted form): `π.pullExt` is injective and its
untwist has image equal to the scheme-theoretic `ker π`-invariants of `FirstExt_L^{(-1)}`. -/
theorem pullExt_injective_and_untwist_range (redL : L.Reductive) (redG : G.Reductive) :
    Function.Injective π.pullExt ∧
    (Untwist.extend π.pullExt).range = π.kernelFixed (L.extUntwist redL.smooth) := by
  have : IsDomain A := redL.domain
  have : CharP A 2 := L.coordinate_char
  obtain ⟨FL⟩ := flag_existence K L redL
  let FG := hπ.pushFlag redL redG FL
  obtain ⟨dL⟩ := FL.data_exists redL
  obtain ⟨dG⟩ := FG.data_exists redG
  obtain ⟨rL⟩ := (dL.orbits redL).existence
  let rG := hπ.pushCascade redL redG dL dG rL
  obtain ⟨hnL, hxL, _, hL⟩ := (dL.orbits redL).manuscript rL
  obtain ⟨hnG, hxG, _, hG⟩ := (dG.orbits redG).manuscript rG
  let XL := L.coneAction redL.smooth
  let XG := G.coneAction redG.smooth
  let yL := coneEval rL.X hxL
  let yG := coneEval rG.X hxG
  let φL : Untwist K L.FirstExt →ₐ[K] A := XL.orbitRoot yL redL.extEvaluation.toAlgHom redL.smooth
  let φG : Untwist K G.FirstExt →ₐ[K] B := XG.orbitRoot yG redG.extEvaluation.toAlgHom redG.smooth
  have hcomm (x : Untwist K G.FirstExt) : φL (Untwist.extend π.pullExt x) = π.pull (φG x) := by
    apply frobenius_inj A 2
    change φL (Untwist.extend π.pullExt x) ^ 2 = (π.pull (φG x)) ^ 2
    rw [← map_pow π.pull, XL.orbitRoot_sq yL _ redL.smooth, XG.orbitRoot_sq yG _ redG.smooth,
      AlgebraAction.pullOrbit_apply, AlgebraAction.pullOrbit_apply]
    change XL.orbitAt yL (redL.extEvaluation (π.pullExt (Untwist.val x))).val =
      π.pull (XG.orbitAt yG (redG.extEvaluation (Untwist.val x)).val)
    have hnat := (Direct.natural redL redG π (Direct.maps redL) (Direct.maps redG)).cup (Untwist.val x)
    change redL.extEvaluation (π.pullExt (Untwist.val x)) =
      π.pullNFirst redL.smooth redG.smooth (redG.extEvaluation (Untwist.val x)) at hnat
    rw [hnat]
    exact orbitAt_cone_comm redL redG hL hG (hπ.pushCascade_X redL redG dL dG rL) _
  have hφL_inj : Function.Injective φL := XL.orbitRoot_injective yL _ redL.smooth hL.lie.algebra_embedding
  have hφG_inj : Function.Injective φG := XG.orbitRoot_injective yG _ redG.smooth hG.lie.algebra_embedding
  have hinj : Function.Injective π.pullExt := by
    intro u v huv
    apply (Untwist.of K G.FirstExt).injective
    apply hφG_inj
    apply hπ.pull_injective
    rw [← hcomm, ← hcomm]
    exact congrArg φL (congrArg (Untwist.of K L.FirstExt) huv)
  -- Equivariance of `φL` from `L.extUntwist redL.smooth` to `L.leftRegular`.
  obtain ⟨X₁, hX₁_eq, hX₁_iso⟩ := ((Direct.comparison redL).comparison (Direct.maps redL)).cup
  have hext_eq : L.extAction.Equivariant XL (XL.firstInvariants.val.comp redL.extEvaluation.toAlgHom) :=
    fun {R} _ _ p g => by
      rw [← AlgHom.comp_assoc, hX₁_eq p g]
      exact hX₁_iso.forward (p.comp XL.firstInvariants.val) g
  have hφL_eq : (L.extUntwist redL.smooth).Equivariant L.leftRegular φL := by
    apply AlgebraAction.equivariant_of_points (L.separating_of_smooth redL.smooth)
    intro g x
    have hreg : L.leftRegular.act g (φL x) = L.regularL g (φL x) := by
      rw [← AlgebraAction.act_rep, L.leftRegular_points]
    rw [hreg]
    exact (XL.orbitRoot_act yL redL.extEvaluation.toAlgHom redL.smooth L.extAction
      ((L.extAction.frobenius_factor_iff redL.smooth).mpr (L.extAction_frobenius redL.smooth))
      hext_eq g x).symm
  -- Range equality.
  refine ⟨hinj, le_antisymm ?_ ?_⟩
  · exact π.range_le_kernelFixed
      (AlgebraAction.Over.untwist π.ext_over redL.smooth redG.smooth
        ((L.extAction.frobenius_factor_iff redL.smooth).mpr (L.extAction_frobenius redL.smooth))
        ((G.extAction.frobenius_factor_iff redG.smooth).mpr (G.extAction_frobenius redG.smooth)))
  · intro y hy
    have hφy_fixed : φL y ∈ π.kernelFixed L.leftRegular :=
      (π.mem_kernelFixed_of_injective hφL_inj hφL_eq y).mp hy
    rw [hπ.kernelFixed_leftRegular] at hφy_fixed
    obtain ⟨b, hb⟩ := hφy_fixed
    change π.pull b = φL y at hb
    have hb_inv : b ∈ G.rightInvariants (XG.stabilizer yG) := by
      intro h hh
      obtain ⟨g, rfl⟩ := hπ.point_surjective h
      have hgxG : localAd (π.point g) rG.X = rG.X :=
        (cone_stabilizer_iff redG hG (π.point g)).mp hh
      rw [hπ.pushCascade_X redL redG dL dG rL] at hgxG
      have hgxL : localAd g rL.X = rL.X := hπ.stabilizer_nilpotent_lift redL hxL hgxG
      have hgL : g ∈ XL.stabilizer yL := (cone_stabilizer_iff redL hL g).mpr hgxL
      have hφy_inv : φL y ∈ L.rightInvariants (XL.stabilizer yL) :=
        XL.orbitRoot_invariant yL _ redL.smooth y
      apply hπ.pull_injective
      rw [pull_rightPull redL.smooth π g b, hb]
      exact hφy_inv g hgL
    have hb_red : b ∈ XG.reducedRight yG := by
      rw [hG.lie.right_eq]
      exact hb_inv
    let sqG := hG.lie.squareRoot redG.smooth
    let x : Untwist K G.FirstExt := sqG.symm ⟨b, hb_red⟩
    have hφGx : φG x = b := by
      have : IsDomain B := redG.domain
      have : CharP B 2 := G.coordinate_char
      apply frobenius_inj B 2
      change φG x ^ 2 = b ^ 2
      rw [XG.orbitRoot_sq yG _ redG.smooth]
      have hsq := hG.lie.squareRoot_sq redG.smooth x
      rw [AlgEquiv.apply_symm_apply] at hsq
      exact hsq.symm
    refine ⟨x, hφL_inj ?_⟩
    change φL (Untwist.extend π.pullExt x) = φL y
    rw [hcomm x, hφGx, hb]

theorem pullT_injective (redL : L.Reductive) (redG : G.Reductive) :
    Function.Injective π.pullT :=
  (hπ.pullT_injective_and_untwist_range redL redG).1

theorem pullExt_injective (redL : L.Reductive) (redG : G.Reductive) :
    Function.Injective π.pullExt :=
  (hπ.pullExt_injective_and_untwist_range redL redG).1

theorem pullH_injective (redL : L.Reductive) (redG : G.Reductive) :
    Function.Injective π.pullH := by
  intro x y hxy
  apply G.barExt.injective
  apply hπ.pullExt_injective redL redG
  rw [π.pullExt_barExt, π.pullExt_barExt, hxy]

theorem pullT_untwist_range (redL : L.Reductive) (redG : G.Reductive) :
    (Untwist.extend π.pullT).range = π.kernelFixed (L.tateUntwist redL.smooth) :=
  (hπ.pullT_injective_and_untwist_range redL redG).2

theorem pullExt_untwist_range (redL : L.Reductive) (redG : G.Reductive) :
    (Untwist.extend π.pullExt).range = π.kernelFixed (L.extUntwist redL.smooth) :=
  (hπ.pullExt_injective_and_untwist_range redL redG).2

theorem pullH_untwist_range (redL : L.Reductive) (redG : G.Reductive) :
    (Untwist.extend π.pullH).range = π.kernelFixed (L.cupUntwist redL.smooth) := by
  ext y
  have hbar := (L.untwistBar redL.smooth).symm
  have heq : y ∈ π.kernelFixed (L.cupUntwist redL.smooth) ↔
      (Untwist.equiv L.barExt.symm).symm y ∈ π.kernelFixed (L.extUntwist redL.smooth) :=
    π.mem_kernelFixed_of_injective (Untwist.equiv L.barExt.symm).symm.injective hbar.forward y
  rw [heq, ← hπ.pullExt_untwist_range redL redG]
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : π.pullH (Untwist.val x) = Untwist.val y := congrArg Untwist.val hx
    refine ⟨Untwist.equiv G.barExt x, ?_⟩
    apply (Untwist.of K L.FirstExt).symm.injective
    change π.pullExt (G.barExt (Untwist.val x)) = L.barExt (Untwist.val y)
    rw [π.pullExt_barExt, hx']
  · rintro ⟨x, hx⟩
    refine ⟨Untwist.equiv G.barExt.symm x, ?_⟩
    apply (Untwist.of K L.H).symm.injective
    change π.pullH (G.barExt.symm (Untwist.val x)) = Untwist.val y
    apply L.barExt.injective
    rw [← π.pullExt_barExt, AlgEquiv.apply_symm_apply]
    exact congrArg Untwist.val hx

/-- Proposition `prop:centralimages` (`eq:images`) for Tate cohomology with the
descended `L^{(1)}`-action: `π.pullT.range = (L.T)^{ker(π^{(1)})}`. -/
theorem pullT_range_eq (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.T}
    (hy : L.tateAction.Over Y L.relativeFrobenius (AlgHom.id K L.T)) :
    π.pullT.range = π.frobeniusTwist.kernelFixed Y := by
  ext z
  rw [π.mem_kernelFixed_frobeniusTwist_iff L.tateAction redL.smooth (L.tate_factors redL.smooth) hy z]
  change z ∈ π.pullT.range ↔ Untwist.of K L.T z ∈ π.kernelFixed (L.tateUntwist redL.smooth)
  rw [← hπ.pullT_untwist_range redL redG]
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Untwist.of K G.T x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨Untwist.val x, (Untwist.of K L.T).injective hx⟩

/-- Proposition `prop:centralimages` (`eq:images`) for `FirstExt` with the
descended `L^{(1)}`-action: `π.pullExt.range = (L.FirstExt)^{ker(π^{(1)})}`. -/
theorem pullExt_range_eq (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.FirstExt}
    (hy : L.extAction.Over Y L.relativeFrobenius (AlgHom.id K L.FirstExt)) :
    π.pullExt.range = π.frobeniusTwist.kernelFixed Y := by
  ext z
  rw [π.mem_kernelFixed_frobeniusTwist_iff L.extAction redL.smooth
      ((L.extAction.frobenius_factor_iff redL.smooth).mpr (L.extAction_frobenius redL.smooth)) hy z]
  change z ∈ π.pullExt.range ↔ Untwist.of K L.FirstExt z ∈ π.kernelFixed (L.extUntwist redL.smooth)
  rw [← hπ.pullExt_untwist_range redL redG]
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Untwist.of K G.FirstExt x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨Untwist.val x, (Untwist.of K L.FirstExt).injective hx⟩

/-- Proposition `prop:centralimages` (`eq:images`) for `H` with the
descended `L^{(1)}`-action: `π.pullH.range = (L.H)^{ker(π^{(1)})}`. -/
theorem pullH_range_eq (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.H}
    (hy : L.cupAction.Over Y L.relativeFrobenius (AlgHom.id K L.H)) :
    π.pullH.range = π.frobeniusTwist.kernelFixed Y := by
  ext z
  rw [π.mem_kernelFixed_frobeniusTwist_iff L.cupAction redL.smooth (L.cup_factors redL.smooth) hy z]
  change z ∈ π.pullH.range ↔ Untwist.of K L.H z ∈ π.kernelFixed (L.cupUntwist redL.smooth)
  rw [← hπ.pullH_untwist_range redL redG]
  simp only [AlgHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Untwist.of K G.H x, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨Untwist.val x, (Untwist.of K L.H).injective hx⟩

/-- Packaged `K`-algebra isomorphism `G.T ≃ₐ[K] (L.T)^{C^{(1)}}`. -/
def pullTEquiv (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.T}
    (hy : L.tateAction.Over Y L.relativeFrobenius (AlgHom.id K L.T)) :
    G.T ≃ₐ[K] π.frobeniusTwist.kernelFixed Y :=
  (AlgEquiv.ofInjective π.pullT (hπ.pullT_injective redL redG)).trans
    (Subalgebra.equivOfEq _ _ (hπ.pullT_range_eq redL redG hy))

/-- Packaged `K`-algebra isomorphism `G.FirstExt ≃ₐ[K] (L.FirstExt)^{C^{(1)}}`. -/
def pullExtEquiv (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.FirstExt}
    (hy : L.extAction.Over Y L.relativeFrobenius (AlgHom.id K L.FirstExt)) :
    G.FirstExt ≃ₐ[K] π.frobeniusTwist.kernelFixed Y :=
  (AlgEquiv.ofInjective π.pullExt (hπ.pullExt_injective redL redG)).trans
    (Subalgebra.equivOfEq _ _ (hπ.pullExt_range_eq redL redG hy))

/-- Packaged `K`-algebra isomorphism `G.H ≃ₐ[K] (L.H)^{C^{(1)}}`. -/
def pullHEquiv (redL : L.Reductive) (redG : G.Reductive)
    {Y : L.frobeniusTwist.AlgebraAction L.H}
    (hy : L.cupAction.Over Y L.relativeFrobenius (AlgHom.id K L.H)) :
    G.H ≃ₐ[K] π.frobeniusTwist.kernelFixed Y :=
  (AlgEquiv.ofInjective π.pullH (hπ.pullH_injective redL redG)).trans
    (Subalgebra.equivOfEq _ _ (hπ.pullH_range_eq redL redG hy))

end CentralIsogeny
end CentralDescentImages
end
end CharTwo.AffineGroup
