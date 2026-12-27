import CharTwo.ExampleGL2Cone
import CharTwo.SymbolPGLNatural
import CharTwo.SymbolPGLSquares
import CharTwo.FunctorLaws

/-!
# Cohomology ring H_{GL₂}, FirstExt_{GL₂}, and H_{GL₂} = k[N_{GL₂}]²

Computes the cycles of the polynomial differential on `gl₂` directly over any
characteristic-two field `K`, proving:
* every cohomology class evaluates into `squares K (GL2.group K).Cone`
  (`invariants_eq_squares : invariants K = squares K (N K)`),
* `(toPGL K).pullExt`, `(toPGL K).pullH`, and `(toPGL K).pullGrT` are
  algebra isomorphisms identifying `FirstExt_{GL₂}`, `H_{GL₂}`, and `GrT_{GL₂}`
  with `K[u², uv, v²]`,
* compatibility with `toSL : SL₂ → GL₂` and `isogeny : SL₂ × G_m → GL₂`.
-/
namespace CharTwo.GL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type
attribute [local instance] PGL2.finite_type
attribute [local instance] SL2Gm.finite_type

theorem theoremA : (group K).EvaluationAndSymbols (reductive K).smooth :=
  (reductive K).evaluation_and_symbols

abbrev invariants := ((group K).coneAction (reductive K).smooth).firstInvariants
abbrev maps := (reductive K).maps

/-! ### Direct cycle calculation in `(h₁, w, u, v)` coordinates -/

private abbrev Q3 := MvPolynomial (Fin 3) K

private def img₃ : Q3 K →ₐ[K] (group K).Q := aeval ![h₁ K, u K, v K]

private theorem img₃_h : img₃ K (X 0) = h₁ K := aeval_X ![h₁ K, u K, v K] 0
private theorem img₃_u : img₃ K (X 1) = u K := aeval_X ![h₁ K, u K, v K] 1
private theorem img₃_v : img₃ K (X 2) = v K := aeval_X ![h₁ K, u K, v K] 2

private theorem toSL_comp_img₃ : (toSL K).pullQ.comp (img₃ K) = SL2.tangentMap K := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply]
  fin_cases i
  · change (toSL K).pullQ (img₃ K (X 0)) = SL2.tangentMap K (X 0)
    rw [img₃_h, SL2.tangentMap_h, toSL_pullQ_h₁]
  · change (toSL K).pullQ (img₃ K (X 1)) = SL2.tangentMap K (X 1)
    rw [img₃_u, SL2.tangentMap_u, toSL_pullQ_u]
  · change (toSL K).pullQ (img₃ K (X 2)) = SL2.tangentMap K (X 2)
    rw [img₃_v, SL2.tangentMap_v, toSL_pullQ_v]

private theorem toSL_img₃_injective : Function.Injective ((toSL K).pullQ.comp (img₃ K)) := by
  rw [toSL_comp_img₃]
  exact (SL2.cotangent K).injective

private theorem w_ne_zero : w K ≠ 0 := by
  intro h
  have he := congrArg (atMatrix K ![(1 : K), 0, 0, 0]) h
  rw [w, map_add, atMatrix_h₁, atMatrix_h₂, map_zero] at he
  simp at he

private theorem decomp_w (z : (group K).Q) :
    ∃ (p₀ p₁ : Q3 K) (r : (group K).Q),
      z = img₃ K p₀ + w K * img₃ K p₁ + w K ^ 2 * r := by
  obtain ⟨f, rfl⟩ := (cotangent K).surjective z
  change ∃ (p₀ p₁ : Q3 K) (r : (group K).Q),
    tangentMap K f = img₃ K p₀ + w K * img₃ K p₁ + w K ^ 2 * r
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c, 0, 0, ?_⟩
    rw [C_eq_algebraMap, C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes, map_zero,
      mul_zero, mul_zero, add_zero, add_zero]
  | add f g hf hg =>
    obtain ⟨p₀, p₁, r, h1⟩ := hf
    obtain ⟨q₀, q₁, s, h2⟩ := hg
    refine ⟨p₀ + q₀, p₁ + q₁, r + s, ?_⟩
    rw [map_add, map_add, map_add, h1, h2]; ring
  | mul_X f i hf =>
    obtain ⟨p₀, p₁, r, h1⟩ := hf
    rw [map_mul, h1]
    fin_cases i
    · refine ⟨p₀ * X 0, p₁ * X 0, r * h₁ K, ?_⟩
      change _ * tangentMap K (X 0) = _
      rw [tangentMap_h₁, map_mul, map_mul, img₃_h]; ring
    · refine ⟨p₀ * X 1, p₁ * X 1, r * u K, ?_⟩
      change _ * tangentMap K (X 1) = _
      rw [tangentMap_u, map_mul, map_mul, img₃_u]; ring
    · refine ⟨p₀ * X 2, p₁ * X 2, r * v K, ?_⟩
      change _ * tangentMap K (X 2) = _
      rw [tangentMap_v, map_mul, map_mul, img₃_v]; ring
    · refine ⟨p₀ * X 0, p₀ + p₁ * X 0, img₃ K p₁ + r * h₁ K + w K * r, ?_⟩
      change _ * tangentMap K (X 3) = _
      rw [tangentMap_h₂, map_add, map_mul, map_mul, img₃_h]
      have hh₂ : h₂ K = h₁ K + w K := by rw [w, ← add_assoc, twice K, zero_add]
      rw [hh₂]; ring

private def GoodE (x : (group K).Q) : Prop :=
  (D K).d x = 0 ∧ res K x ∈ squares K (N K) ∧ x ∈ (img₃ K).range

private def GoodO (x : (group K).Q) : Prop :=
  (D K).d x = w K * x ∧ res K (u K * x) ∈ squares K (N K) ∧
    res K (v K * x) ∈ squares K (N K) ∧ x ∈ (img₃ K).range

private theorem goodE_zero : GoodE K 0 :=
  ⟨map_zero _, by rw [map_zero]; exact (squares K (N K)).zero_mem, (img₃ K).range.zero_mem⟩

private theorem goodO_zero : GoodO K 0 :=
  ⟨by rw [map_zero, mul_zero], by rw [mul_zero, map_zero]; exact (squares K (N K)).zero_mem,
    by rw [mul_zero, map_zero]; exact (squares K (N K)).zero_mem, (img₃ K).range.zero_mem⟩

private theorem goodE_add {x y : (group K).Q} (hx : GoodE K x) (hy : GoodE K y) :
    GoodE K (x + y) :=
  ⟨by rw [map_add, hx.1, hy.1, add_zero],
    by rw [map_add]; exact (squares K (N K)).add_mem hx.2.1 hy.2.1,
    (img₃ K).range.add_mem hx.2.2 hy.2.2⟩

private theorem goodO_add {x y : (group K).Q} (hx : GoodO K x) (hy : GoodO K y) :
    GoodO K (x + y) :=
  ⟨by rw [map_add, hx.1, hy.1, mul_add],
    by rw [mul_add, map_add]; exact (squares K (N K)).add_mem hx.2.1 hy.2.1,
    by rw [mul_add, map_add]; exact (squares K (N K)).add_mem hx.2.2.1 hy.2.2.1,
    (img₃ K).range.add_mem hx.2.2.2 hy.2.2.2⟩

private theorem goodE_mul_h1_sq {x : (group K).Q} (hx : GoodE K x) : GoodE K (h₁ K ^ 2 * x) := by
  refine ⟨by rw [(D K).sq_mul, hx.1, mul_zero], ?_, ?_⟩
  · rw [map_mul, map_pow]
    exact (squares K (N K)).mul_mem (sq_mem K (res K (h₁ K))) hx.2.1
  · exact (img₃ K).range.mul_mem ((img₃ K).range.pow_mem ⟨X 0, img₃_h K⟩ 2) hx.2.2

private theorem goodO_mul_h1_sq {x : (group K).Q} (hx : GoodO K x) : GoodO K (h₁ K ^ 2 * x) := by
  refine ⟨by rw [(D K).sq_mul, hx.1]; ring, ?_, ?_, ?_⟩
  · rw [mul_left_comm, map_mul, map_pow]
    exact (squares K (N K)).mul_mem (sq_mem K (res K (h₁ K))) hx.2.1
  · rw [mul_left_comm, map_mul, map_pow]
    exact (squares K (N K)).mul_mem (sq_mem K (res K (h₁ K))) hx.2.2.1
  · exact (img₃ K).range.mul_mem ((img₃ K).range.pow_mem ⟨X 0, img₃_h K⟩ 2) hx.2.2.2

private theorem goodE_mul_u {x : (group K).Q} (hx : GoodE K x) : GoodO K (u K * x) := by
  refine ⟨by rw [Differential.product, d_u, hx.1, mul_zero, zero_add]; ring, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← pow_two, map_mul, map_pow]
    exact (squares K (N K)).mul_mem (sq_mem K (res K (u K))) hx.2.1
  · rw [← mul_assoc, mul_comm (v K) (u K), map_mul, map_mul, square_on_cone]
    exact (squares K (N K)).mul_mem (sq_mem K (res K (h₁ K))) hx.2.1
  · exact (img₃ K).range.mul_mem ⟨X 1, img₃_u K⟩ hx.2.2

private theorem goodE_mul_v {x : (group K).Q} (hx : GoodE K x) : GoodO K (v K * x) := by
  refine ⟨by rw [Differential.product, d_v, hx.1, mul_zero, zero_add]; ring, ?_, ?_, ?_⟩
  · rw [← mul_assoc, map_mul, map_mul, square_on_cone]
    exact (squares K (N K)).mul_mem (sq_mem K (res K (h₁ K))) hx.2.1
  · rw [← mul_assoc, ← pow_two, map_mul, map_pow]
    exact (squares K (N K)).mul_mem (sq_mem K (res K (v K))) hx.2.1
  · exact (img₃ K).range.mul_mem ⟨X 2, img₃_v K⟩ hx.2.2

private theorem goodO_mul_u {x : (group K).Q} (hx : GoodO K x) : GoodE K (u K * x) := by
  refine ⟨?_, hx.2.1, (img₃ K).range.mul_mem ⟨X 1, img₃_u K⟩ hx.2.2.2⟩
  rw [Differential.product, d_u, hx.1]
  have heq : u K * (w K * x) + x * ((h₁ K + h₂ K) * u K) =
      w K * u K * x + w K * u K * x := by ring
  rw [heq, twice K]

private theorem goodO_mul_v {x : (group K).Q} (hx : GoodO K x) : GoodE K (v K * x) := by
  refine ⟨?_, hx.2.2.1, (img₃ K).range.mul_mem ⟨X 2, img₃_v K⟩ hx.2.2.2⟩
  rw [Differential.product, d_v, hx.1]
  have heq : v K * (w K * x) + x * ((h₁ K + h₂ K) * v K) =
      w K * v K * x + w K * v K * x := by ring
  rw [heq, twice K]

private def Split3 (p : Q3 K) : Prop :=
  ∃ E O BE BO : (group K).Q,
    img₃ K p = E + O + h₁ K * (BE + BO) ∧
    GoodE K E ∧ GoodO K O ∧ GoodE K BE ∧ GoodO K BO

private theorem split3 (p : Q3 K) : Split3 K p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨algebraMap K (group K).Q c, 0, 0, 0, ?_, ?_, goodO_zero K, goodE_zero K, goodO_zero K⟩
    · rw [C_eq_algebraMap, AlgHom.commutes]; simp
    · exact ⟨Derivation.map_algebraMap _ _,
        by rw [AlgHom.commutes]; exact (squares K (N K)).algebraMap_mem c,
        (img₃ K).range.algebraMap_mem c⟩
  | add p q hp hq =>
    obtain ⟨E₁, O₁, BE₁, BO₁, h1, hE₁, hO₁, hBE₁, hBO₁⟩ := hp
    obtain ⟨E₂, O₂, BE₂, BO₂, h2, hE₂, hO₂, hBE₂, hBO₂⟩ := hq
    refine ⟨E₁ + E₂, O₁ + O₂, BE₁ + BE₂, BO₁ + BO₂, ?_,
      goodE_add K hE₁ hE₂, goodO_add K hO₁ hO₂, goodE_add K hBE₁ hBE₂, goodO_add K hBO₁ hBO₂⟩
    rw [map_add, h1, h2]; ring
  | mul_X p i hp =>
    obtain ⟨E, O, BE, BO, h1, hE, hO, hBE, hBO⟩ := hp
    fin_cases i
    · refine ⟨h₁ K ^ 2 * BE, h₁ K ^ 2 * BO, E, O, ?_,
        goodE_mul_h1_sq K hBE, goodO_mul_h1_sq K hBO, hE, hO⟩
      change img₃ K (p * X 0) = _
      rw [map_mul, h1, img₃_h]; ring
    · refine ⟨u K * O, u K * E, u K * BO, u K * BE, ?_,
        goodO_mul_u K hO, goodE_mul_u K hE, goodO_mul_u K hBO, goodE_mul_u K hBE⟩
      change img₃ K (p * X 1) = _
      rw [map_mul, h1, img₃_u]; ring
    · refine ⟨v K * O, v K * E, v K * BO, v K * BE, ?_,
        goodO_mul_v K hO, goodE_mul_v K hE, goodO_mul_v K hBO, goodE_mul_v K hBE⟩
      change img₃ K (p * X 2) = _
      rw [map_mul, h1, img₃_v]; ring

private theorem d_split3 {E O BE BO : (group K).Q}
    (hE : GoodE K E) (hO : GoodO K O) (hBE : GoodE K BE) (hBO : GoodO K BO) :
    (D K).d (E + O + h₁ K * (BE + BO)) =
      (h₁ K ^ 2 + u K * v K) * (BE + BO) + w K * (O + h₁ K * BO) := by
  rw [map_add, map_add, hE.1, hO.1, Differential.product, d_h₁, map_add, hBE.1, hBO.1]
  ring

theorem cycle_mem_squares (z : (D K).cycles) : res K z.val ∈ squares K (N K) := by
  obtain ⟨p₀, p₁, r, hz⟩ := decomp_w K z.val
  obtain ⟨E₀, O₀, BE₀, BO₀, hp₀, hE₀, hO₀, hBE₀, hBO₀⟩ := split3 K p₀
  obtain ⟨E₁, O₁, BE₁, BO₁, hp₁, hE₁, hO₁, hBE₁, hBO₁⟩ := split3 K p₁
  have hdz : (D K).d z.val = 0 := (D K).d_cycle z
  have hdw : (D K).d z.val =
      (h₁ K ^ 2 + u K * v K) * (BE₀ + BO₀) +
      w K * (O₀ + h₁ K * BO₀ + (h₁ K ^ 2 + u K * v K) * (BE₁ + BO₁) +
        w K * (img₃ K p₁ + (O₁ + h₁ K * BO₁) + (D K).d r)) := by
    rw [hz, map_add, map_add, hp₀, d_split3 K hE₀ hO₀ hBE₀ hBO₀,
      (D K).product (w K) (img₃ K p₁), d_w, hp₁, d_split3 K hE₁ hO₁ hBE₁ hBO₁,
      (D K).sq_mul]
    ring
  rw [hdz] at hdw
  have hsl : (toSL K).pullQ (BE₀ + BO₀) = 0 := by
    have h0 := congrArg (toSL K).pullQ hdw.symm
    rw [map_zero, map_add, map_mul, map_mul, toSL_pullQ_w, zero_mul, add_zero,
      map_add, map_pow, map_mul, toSL_pullQ_h₁, toSL_pullQ_u, toSL_pullQ_v] at h0
    exact (mul_eq_zero.mp h0).resolve_left (SL2.quadratic_ne K)
  have hB0 : BE₀ + BO₀ = 0 := by
    obtain ⟨b, hb⟩ := (img₃ K).range.add_mem hBE₀.2.2 hBO₀.2.2.2
    rw [← hb] at hsl ⊢
    have hb0 : b = 0 := toSL_img₃_injective K (hsl.trans (map_zero _).symm)
    rw [hb0, map_zero]
  have hBO0 : BO₀ = 0 := by
    have hdB := congrArg (D K).d hB0
    rw [map_add, hBE₀.1, hBO₀.1, zero_add, map_zero] at hdB
    exact (mul_eq_zero.mp hdB).resolve_left (w_ne_zero K)
  rw [hB0, hBO0, mul_zero, zero_add, mul_zero, add_zero] at hdw
  have hcancel : O₀ + (h₁ K ^ 2 + u K * v K) * (BE₁ + BO₁) +
      w K * (img₃ K p₁ + (O₁ + h₁ K * BO₁) + (D K).d r) = 0 :=
    (mul_eq_zero.mp hdw.symm).resolve_left (w_ne_zero K)
  have hresO0 : res K O₀ = 0 := by
    have h0 := congrArg (res K) hcancel
    rw [map_zero, map_add, map_add, map_mul, map_mul, res_w, zero_mul, add_zero] at h0
    have hq0 : res K (h₁ K ^ 2 + u K * v K) = 0 := by
      rw [map_add, map_pow, map_mul, square_on_cone, twice K]
    rw [hq0, zero_mul, add_zero] at h0
    exact h0
  have hresz : res K z.val = res K E₀ := by
    rw [hz, hp₀, hB0, mul_zero, add_zero, map_add, map_add, map_add, map_mul, map_mul, map_pow,
      res_w, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, add_zero, hresO0,
      add_zero]
  rw [hresz]
  exact hE₀.2.1

/-! ### Identification of `H_{GL₂}`, `FirstExt_{GL₂}`, `GrT_{GL₂}`, and `H_{GL₂} = k[N_{GL₂}]²` -/

theorem toSL_pullN_comp_toPGL (x : (PGL2.group K).Cone) :
    (toSL K).pullN ((toPGL K).pullN x) = (PGL2.projection K).pullN x := by
  have h := congrArg (fun f : (SL2.group K).Hom (PGL2.group K) => f.pullN x) (toPGL_comp_toSL K)
  rw [AffineGroup.Hom.pullN_comp] at h
  exact h

theorem invariants_eq_squares : invariants K = squares K (N K) := by
  have h1 : invariants K ≤ squares K (N K) := by
    intro y hy
    obtain ⟨x, hx⟩ := (maps K).cup.surjective ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := (group K).extComparison.symm.surjective x
    obtain ⟨z, rfl⟩ := (D K).cls_surjective w
    have heq : y = res K z.val := (congrArg Subtype.val hx).symm.trans ((maps K).cycle z)
    rw [heq]
    exact cycle_mem_squares K z
  have h2 : squares K (N K) ≤ (PGL2.invariants K).map (toPGL K).pullN := by
    intro z hz
    have hsl : (toSL K).pullN z ∈ squares K (SL2.group K).Cone :=
      map_mem_squares (toSL K).pullN hz
    rw [← PGL2.squares_on_SL K] at hsl
    obtain ⟨y, hy, hyz⟩ := hsl
    refine ⟨y, hy, (coneToSL K).injective ?_⟩
    change (toSL K).pullN ((toPGL K).pullN y) = (toSL K).pullN z
    rw [toSL_pullN_comp_toPGL]
    exact hyz
  have h3 : (PGL2.invariants K).map (toPGL K).pullN ≤ invariants K := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((toPGL K).pullNFirst (reductive K).smooth (PGL2.reductive K).smooth ⟨y, hy⟩).property
  exact le_antisymm h1 (h2.trans h3)

theorem pullN_toPGL_invariants :
    (PGL2.invariants K).map (toPGL K).pullN = invariants K := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ((toPGL K).pullNFirst (reductive K).smooth (PGL2.reductive K).smooth ⟨y, hy⟩).property
  · rw [invariants_eq_squares]
    intro z hz
    have hsl : (toSL K).pullN z ∈ squares K (SL2.group K).Cone :=
      map_mem_squares (toSL K).pullN hz
    rw [← PGL2.squares_on_SL K] at hsl
    obtain ⟨y, hy, hyz⟩ := hsl
    refine ⟨y, hy, (coneToSL K).injective ?_⟩
    change (toSL K).pullN ((toPGL K).pullN y) = (toSL K).pullN z
    rw [toSL_pullN_comp_toPGL]
    exact hyz

theorem natural_toPGL :
    (reductive K).comparisonActions.Natural (PGL2.reductive K).comparisonActions
      (toPGL K) (maps K) (PGL2.maps K) :=
  (reductive K).rational_natural (PGL2.reductive K) _ _ _

theorem natural_toSL :
    (SL2.reductive K).comparisonActions.Natural (reductive K).comparisonActions
      (toSL K) (SL2.reductive K).maps (maps K) :=
  (SL2.reductive K).rational_natural (reductive K) _ _ _

theorem toSL_pullExt_comp_toPGL (z : (PGL2.group K).FirstExt) :
    (toSL K).pullExt ((toPGL K).pullExt z) = (PGL2.projection K).pullExt z := by
  have h := congrArg (fun f : (SL2.group K).Hom (PGL2.group K) => f.pullExt z) (toPGL_comp_toSL K)
  rw [AffineGroup.Hom.pullExt_comp] at h
  exact h

theorem pullExt_toPGL_injective : Function.Injective (toPGL K).pullExt := by
  intro x y h
  exact PGL2.pullExt_injective K ((toSL_pullExt_comp_toPGL K x).symm.trans
    ((congrArg (toSL K).pullExt h).trans (toSL_pullExt_comp_toPGL K y)))

theorem pullExt_toPGL_surjective : Function.Surjective (toPGL K).pullExt := by
  intro x
  have hx : ((maps K).cup x).val ∈ (PGL2.invariants K).map (toPGL K).pullN := by
    rw [pullN_toPGL_invariants]
    exact ((maps K).cup x).property
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨z, hz⟩ := (PGL2.maps K).cup.surjective ⟨y, hy⟩
  refine ⟨z, (maps K).cup.injective (Subtype.ext ?_)⟩
  rw [(natural_toPGL K).squares.cup]
  change (toPGL K).pullN ((PGL2.maps K).cup z).val = ((maps K).cup x).val
  rw [hz]
  exact hyx

def pullExtEquiv : (PGL2.group K).FirstExt ≃ₐ[K] (group K).FirstExt :=
  AlgEquiv.ofBijective (toPGL K).pullExt ⟨pullExt_toPGL_injective K, pullExt_toPGL_surjective K⟩

theorem pullExtEquiv_apply (z : (PGL2.group K).FirstExt) :
    pullExtEquiv K z = (toPGL K).pullExt z := rfl

def pullHEquiv : (PGL2.group K).H ≃ₐ[K] (group K).H :=
  (PGL2.group K).barExt.trans ((pullExtEquiv K).trans (group K).barExt.symm)

theorem pullHEquiv_apply (z : (PGL2.group K).H) :
    pullHEquiv K z = (toPGL K).pullH z := by
  change (group K).barExt.symm ((toPGL K).pullExt ((PGL2.group K).barExt z)) = _
  rw [(toPGL K).pullExt_barExt, AlgEquiv.symm_apply_apply]

def pullGrTEquiv : (PGL2.group K).GrT ≃ₐ[K] (group K).GrT :=
  (PGL2.maps K).symbol.trans ((pullExtEquiv K).trans (maps K).symbol.symm)

theorem pullGrTEquiv_apply (z : (PGL2.group K).GrT) :
    pullGrTEquiv K z = (toPGL K).pullGrT z := by
  apply (maps K).symbol.injective
  rw [(natural_toPGL K).squares.symbol]
  exact (maps K).symbol.apply_symm_apply _

def cohomology : (group K).FirstExt ≃ₐ[K] PGL2.E K :=
  (pullExtEquiv K).symm.trans (PGL2.cohomology K)

def cup : (group K).H ≃ₐ[K] PGL2.E K :=
  (group K).barExt.trans (cohomology K)

def graded : (group K).GrT ≃ₐ[K] PGL2.E K :=
  (maps K).symbol.trans (cohomology K)

theorem cohomology_pullExt (y : (PGL2.group K).FirstExt) :
    cohomology K ((toPGL K).pullExt y) = PGL2.cohomology K y :=
  congrArg (PGL2.cohomology K) ((pullExtEquiv K).symm_apply_apply y)

theorem cup_pullH (y : (PGL2.group K).H) :
    cup K ((toPGL K).pullH y) = PGL2.cup K y := by
  change cohomology K ((group K).barExt ((toPGL K).pullH y)) =
    PGL2.cohomology K ((PGL2.group K).barExt y)
  rw [← (toPGL K).pullExt_barExt, cohomology_pullExt]

theorem graded_pullGrT (y : (PGL2.group K).GrT) :
    graded K ((toPGL K).pullGrT y) = PGL2.graded K y := by
  change cohomology K ((maps K).symbol ((toPGL K).pullGrT y)) =
    PGL2.cohomology K ((PGL2.maps K).symbol y)
  rw [(natural_toPGL K).squares.symbol, cohomology_pullExt]

theorem cohomology_val_pullExt (y : (PGL2.group K).FirstExt) :
    (cohomology K ((toPGL K).pullExt y)).val = PGL2.value K y :=
  (congrArg Subtype.val (cohomology_pullExt K y)).trans (PGL2.cohomology_val K y)

set_option maxHeartbeats 600000 in
theorem degree (n : ℕ) (z : (group K).FirstExt) :
    z ∈ (group K).FirstExtq n ↔ (cohomology K z).val.IsHomogeneous n := by
  obtain ⟨y, hy⟩ := pullExt_toPGL_surjective K z
  have hc : (cohomology K z).val = PGL2.value K y := by
    rw [← hy]
    exact cohomology_val_pullExt K y
  rw [hc, ← hy]
  constructor
  · intro h
    have hsl : (PGL2.projection K).pullExt y ∈ (SL2.group K).FirstExtq n :=
      (toSL_pullExt_comp_toPGL K y) ▸ (toSL K).pullExt_degree h
    exact (SL2.cohomology_degree K n (PGL2.value K y)).mp (PGL2.pullExt K y ▸ hsl)
  · intro h
    exact (toPGL K).pullExt_degree ((PGL2.degree K n y).mpr h)

theorem no_odd {n : ℕ} (hn : Odd n) : (group K).FirstExtq n = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  apply (Submodule.mem_bot K).mpr
  apply (cohomology K).injective
  rw [map_zero]
  exact Subtype.ext (PGL2.odd_zero K hn ((degree K n z).mp hz) (cohomology K z).property)

theorem cup_degree (n : ℕ) (z : (group K).H) :
    z ∈ (group K).Hq n ↔ (cup K z).val.IsHomogeneous n :=
  ((group K).barExt_mem_iff n z).symm.trans (degree K n _)

set_option maxHeartbeats 600000 in
theorem cup_no_odd {n : ℕ} (hn : Odd n) : (group K).Hq n = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  have h := ((group K).barExt_mem_iff n z).mpr hz
  rw [no_odd K hn, Submodule.mem_bot] at h
  exact (Submodule.mem_bot K).mpr ((group K).barExt.map_eq_zero_iff.mp h)

theorem graded_degree (n : ℕ) (z : (group K).GrT) :
    z ∈ Symbol.grade K (group K).F n ↔ (graded K z).val.IsHomogeneous n :=
  ((reductive K).extSymbol_degree n z).symm.trans (degree K n _)

set_option maxHeartbeats 600000 in
theorem toSL_pullExt (z : (group K).FirstExt) :
    (toSL K).pullExt z = SL2.cohomology K (cohomology K z).val := by
  obtain ⟨y, hy⟩ := pullExt_toPGL_surjective K z
  have hc : (cohomology K z).val = PGL2.value K y := by
    rw [← hy]
    exact cohomology_val_pullExt K y
  rw [hc, ← hy]
  exact (toSL_pullExt_comp_toPGL K y).trans (PGL2.pullExt K y)

set_option maxHeartbeats 600000 in
theorem toSL_pullH (z : (group K).H) :
    (toSL K).pullH z = SL2.cup K (cup K z).val :=
  (AlgEquiv.eq_symm_apply (SL2.group K).barExt).mpr
    (((toSL K).pullExt_barExt z).symm.trans (toSL_pullExt K ((group K).barExt z)))

set_option maxHeartbeats 600000 in
theorem isogeny_pullExt (z : (group K).FirstExt) :
    (isogeny K).pullExt z = (prSL K).pullExt (SL2.cohomology K (cohomology K z).val) := by
  obtain ⟨y, hy⟩ := pullExt_toPGL_surjective K z
  have hc : (cohomology K z).val = PGL2.value K y := by
    rw [← hy]
    exact cohomology_val_pullExt K y
  rw [hc, ← hy]
  have h1 := DFunLike.congr_fun (AffineGroup.Hom.pullExt_comp (toPGL K) (isogeny K)) y
  have h2 := DFunLike.congr_fun (AffineGroup.Hom.pullExt_comp (PGL2.projection K) (prSL K)) y
  have h3 := congrArg (fun f : (SL2Gm.group K).Hom (PGL2.group K) => f.pullExt y)
    (toPGL_comp_isogeny K)
  exact (h1.symm.trans (h3.trans h2)).trans (congrArg (prSL K).pullExt (PGL2.pullExt K y))

set_option maxHeartbeats 600000 in
theorem isogeny_pullH (z : (group K).H) :
    (isogeny K).pullH z = (prSL K).pullH (SL2.cup K (cup K z).val) := by
  apply (SL2Gm.group K).barExt.injective
  have h1 := (isogeny K).pullExt_barExt z
  have h2 := (prSL K).pullExt_barExt (SL2.cup K (cup K z).val)
  have h3 : (SL2.group K).barExt (SL2.cup K (cup K z).val) =
      SL2.cohomology K (cup K z).val :=
    (SL2.group K).barExt.apply_symm_apply _
  have h4 : (cup K z).val = (cohomology K ((group K).barExt z)).val := rfl
  exact h1.symm.trans ((isogeny_pullExt K ((group K).barExt z)).trans
    ((congrArg (prSL K).pullExt (h4 ▸ h3.symm)).trans h2))

end
end CharTwo.GL2
