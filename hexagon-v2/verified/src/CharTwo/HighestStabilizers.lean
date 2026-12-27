import CharTwo.HighestBorel
import CharTwo.LocalGradeStep
import CharTwo.VertexOrbitStabilizer
import CharTwo.SymbolSLRoots
import CharTwo.VertexMatrixConeJets
import CharTwo.CascadeRank

/-!
# Borel stabilizers of `n` and `X`, and the `SL₂` remark (Lemma 2.2, `cascade.tex` L107–184)

For every connected reductive group `G` over an algebraically closed field `K` of
characteristic two, every flag `F : G.Flag`, every `d : F.Data`, every `r : d.CascadeParameters`,
and every family `E : d.cascade → G.lie` of nonzero negative cascade root vectors (`X = ∑ E i`):

1. **`borel_inter_stabilizer_n`** and **`borel_inter_stabilizer_n_radical`**:
   `(B ∩ C_G(n))(K) = T₀ = Ann_T Γ` and the radical of the scheme-theoretic intersection
   ideal equals `Hull.ideal (T₀ d)`.
2. **`borel_inter_stabilizer_X`** and **`borel_inter_stabilizer_X_radical`**:
   `(B ∩ C_G(X))(K) = T₀` and the radical of the scheme-theoretic intersection ideal
   equals `Hull.ideal (T₀ d)`.
3. **`sl2_T0_vs_Tw0`**: For `SL₂`, `T₀ = 1` whereas the `w₀`-fixed subscheme `T^{w₀}` is
   `μ₂`, and the fundamental character `SL2.ω d` is trivial on `T₀` while restricting to
   a nontrivial character of order two on `T^{w₀}(Trunc K 2)`.
-/
namespace CharTwo.Highest
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data CharTwo.Lattice Polynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A]

section StabilizerN

variable {G : AffineGroup K A} (red : G.Reductive) (F : G.Flag) (d : F.Data)
include red

theorem w0_involutive (a : F.P) : d.w₀ (d.w₀ a) = a := by
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hinv, _, _, _⟩ := r.manuscript red
  have himp : F.Implements r.n d.w₀.toLinearMap := (r.formulas red).representative
  by_contra hne
  obtain ⟨t, ht⟩ := Lattice.separate (K := K) (sub_ne_zero.mpr hne)
  obtain ⟨t₁, ht₁, hc₁⟩ := himp t
  obtain ⟨t₂, ht₂, hc₂⟩ := himp t₁
  have ht2 : t₂ = t := by
    apply F.T.injective
    have hmul : r.n⁻¹ * (r.n⁻¹ * F.T.τ t * r.n) * r.n = F.T.τ t := by
      have hsq : r.n * r.n = 1 := by simpa [sq] using hinv
      have hpinv : r.n⁻¹ = r.n := inv_eq_of_mul_eq_one_right hsq
      rw [hpinv]
      calc
        r.n * (r.n * F.T.τ t * r.n) * r.n = (r.n * r.n) * F.T.τ t * (r.n * r.n) := by group
        _ = F.T.τ t := by rw [hsq, one_mul, mul_one]
    rw [ht₁] at hmul
    exact ht₂.symm.trans hmul
  have heq : character (d.w₀ (d.w₀ a)) t = character a t := by
    change character (d.w₀.toLinearMap (d.w₀.toLinearMap a)) t = character a t
    rw [hc₁, hc₂, ht2]
  apply ht
  rw [sub_eq_add_neg, character_add, character_neg, heq, mul_inv_cancel, character_zero]

/-- On `K`-points, `B ∩ C_G(n) = T₀ = Ann_T Γ` (Lemma 2.2, first equality). -/
theorem borel_centralizer_n_iff (r : d.CascadeParameters) (g : G.Point K) :
    (g ∈ F.plus ∧ r.n⁻¹ * g * r.n = g) ↔ g ∈ T₀ d := by
  have hform := r.formulas red
  constructor
  · rintro ⟨hgB, hcomm⟩
    have hgM : g ∈ F.minus := by
      rw [← hcomm]
      exact (hform.opposite g).mp hgB
    have hgT : g ∈ F.T.τ.range := by
      rw [← F.opposite]
      exact ⟨hgB, hgM⟩
    obtain ⟨t, rfl⟩ := hgT
    refine ⟨t, rfl, fun a ha => ?_⟩
    obtain ⟨t', ht', hch⟩ := hform.representative t
    have htt' : t' = t := F.T.injective (ht'.symm.trans hcomm)
    subst t'
    have hw : d.w₀ a = -a := by
      have h := (d.mem_Γ a).mp ha
      rw [← neg_neg (d.w₀ a), ← h]
    have heq : character (d.w₀ a) t = character a t := hch a
    rw [hw, character_neg] at heq
    have hsq : (character a t : K) ^ 2 = 1 := by
      have hu : character a t * character a t = 1 := by
        rw [← inv_eq_iff_mul_eq_one]
        exact heq
      rw [sq, ← Units.val_mul, hu, Units.val_one]
    apply Units.ext
    apply frobenius_inj K 2
    rw [frobenius_def, frobenius_def, Units.val_one, one_pow]
    exact hsq
  · rintro ⟨t, rfl, ht⟩
    refine ⟨torus_le_plus F ⟨t, rfl⟩, ?_⟩
    obtain ⟨t', ht', hch⟩ := hform.representative t
    have htt' : t' = t := by
      apply Lattice.character_separates_points
      intro a
      rw [← hch a]
      have hdiff : a - d.w₀ a ∈ d.Γ := by
        change (a - d.w₀ a) + d.w₀ (a - d.w₀ a) = 0
        rw [map_sub, w0_involutive red F d a]
        abel
      have h1 := ht (a - d.w₀ a) hdiff
      rw [sub_eq_add_neg, character_add, character_neg, mul_inv_eq_one] at h1
      exact h1.symm
    rw [htt'] at ht'
    exact ht'

/-- `F.plus ⊓ stabilizer(n) = T₀ d` using the `involutionAction` stabilizer. -/
theorem borel_inter_stabilizer_n (r : d.CascadeParameters) (hn : r.n ^ 2 = 1) :
    F.plus ⊓ (G.involutionAction red.smooth).stabilizer (involutionEval r.n hn) = T₀ d := by
  apply Subgroup.ext
  intro g
  change g ∈ F.plus ∧ g ∈ (G.involutionAction red.smooth).stabilizer (involutionEval r.n hn) ↔ _
  rw [← borel_centralizer_n_iff red F d r g]
  apply and_congr_right
  intro _
  rw [← AlgebraAction.schemeStabilizer_field, involution_stabilizer_test]
  have hbase : base K r.n = r.n := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
  rw [hbase]
  constructor
  · intro h
    have hmul : g * r.n = r.n * g := by
      calc
        g * r.n = (g * r.n * g⁻¹) * g := by group
        _ = r.n * g := by rw [h]
    calc
      r.n⁻¹ * g * r.n = r.n⁻¹ * (r.n * g) := by rw [mul_assoc, ← hmul]
      _ = g := by group
  · intro h
    have hmul : g * r.n = r.n * g := by
      calc
        g * r.n = r.n * (r.n⁻¹ * g * r.n) := by group
        _ = r.n * g := by rw [h]
    calc
      g * r.n * g⁻¹ = (r.n * g) * g⁻¹ := by rw [hmul]
      _ = r.n := by group

/-- Scheme-theoretic reduction: `(B ∩ C_G(n))_red = T₀` (equality of radical ideals in `A`). -/
theorem borel_inter_stabilizer_n_radical (r : d.CascadeParameters) (hn : r.n ^ 2 = 1) :
    (Hull.ideal F.plus ⊔
      ((G.involutionAction red.smooth).schemeStabilizer (involutionEval r.n hn)).ideal).radical =
      Hull.ideal (T₀ d) := by
  let S := (G.involutionAction red.smooth).schemeStabilizer (involutionEval r.n hn)
  apply Ideal.ext
  intro a
  rw [← Vertex.vanishes_iff_radical K]
  constructor
  · intro h g hg
    have hgB : g ∈ F.plus := T₀_le_plus d hg
    have hgStab : g ∈ (G.involutionAction red.smooth).stabilizer (involutionEval r.n hn) := by
      have hmem : g ∈ F.plus ⊓
          (G.involutionAction red.smooth).stabilizer (involutionEval r.n hn) := by
        rw [borel_inter_stabilizer_n red F d r hn]
        exact hg
      exact hmem.2
    have hgS : S.ideal ≤ RingHom.ker g.eval.toRingHom := by
      rw [← S.test K g, AlgebraAction.schemeStabilizer_field]
      exact hgStab
    have hker : Hull.ideal F.plus ⊔ S.ideal ≤ RingHom.ker g.eval.toRingHom :=
      sup_le (fun x hx => hx g hgB) hgS
    exact h g.eval hker
  · intro h f hf
    have hgB : (⟨f⟩ : G.Point K) ∈ F.plus := by
      have hcl : G.Closed (F.plus : Set (G.Point K)) := F.positive.1.1
      by_contra hnot
      obtain ⟨φ, hφ_reg, hφ_nz, hφ_van⟩ := hcl ⟨f⟩ hnot
      obtain ⟨b, hb⟩ := hφ_reg.represent
      have hbI : b ∈ Hull.ideal F.plus := fun g hg => by rw [← hb]; exact hφ_van g hg
      have hf0 : f b = 0 := hf (Ideal.mem_sup_left hbI)
      exact hφ_nz (by rw [hb]; exact hf0)
    have hgStab : (⟨f⟩ : G.Point K) ∈
        (G.involutionAction red.smooth).stabilizer (involutionEval r.n hn) := by
      rw [← AlgebraAction.schemeStabilizer_field]
      exact (S.test K ⟨f⟩).mpr (le_sup_right.trans hf)
    have hgT0 : (⟨f⟩ : G.Point K) ∈ T₀ d := by
      rw [← borel_inter_stabilizer_n red F d r hn]
      exact ⟨hgB, hgStab⟩
    exact h ⟨f⟩ hgT0

end StabilizerN

/-! ### 2. Second-order contraction and `(B ∩ C_G(X))_red = T₀` -/

section StabilizerX

variable {G : AffineGroup K A}

/-- Elements of `T.rising η` whose `η`-contraction curve also has zero first derivative at `0`. -/
private def CollapsesOrder2 {r : ℕ} (T : G.Torus r) (η : Lattice r) (x : G.Point K) : Prop :=
  ∀ a : A, ∃ p : K[X], p.eval 0 = G.ε a ∧ p.coeff 1 = 0 ∧
    ∀ z : Kˣ, p.eval (z : K) = (T.flow η z x).eval a

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem collapsesOrder2_mul {r : ℕ} {T : G.Torus r} {η : Lattice r}
    {x y : G.Point K} (hx : CollapsesOrder2 T η x) (hy : CollapsesOrder2 T η y) :
    CollapsesOrder2 T η (x * y) := by
  intro a
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (G.Δ a)
  choose p hp0 hp1 hpe using hx
  choose q hq0 hq1 hqe using hy
  refine ⟨∑ i ∈ S, p i.1 * q i.2, ?_, ?_, fun z => ?_⟩
  · have he : G.ε a = ((1 : G.Point K) * 1).eval a := by
      rw [one_mul, Point.one_eval, Algebra.algebraMap_self_apply]
    rw [he, Point.mul_eval, hS]
    simp only [eval_finsetSum, eval_mul, hp0, hq0, map_sum,
      Algebra.TensorProduct.productMap_apply_tmul, Point.one_eval, Algebra.algebraMap_self_apply]
  · change (Polynomial.lcoeff K 1) (∑ i ∈ S, p i.1 * q i.2) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change (p i.1 * q i.2).coeff 1 = 0
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [hp1, hq1]
  · rw [map_mul, Point.mul_eval, hS]
    simp only [eval_finsetSum, eval_mul, hpe, hqe, map_sum,
      Algebra.TensorProduct.productMap_apply_tmul]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem collapsesOrder2_inv {r : ℕ} {T : G.Torus r} {η : Lattice r}
    {x : G.Point K} (hx : CollapsesOrder2 T η x) :
    CollapsesOrder2 T η x⁻¹ := by
  intro a
  obtain ⟨p, hp0, hp1, hpe⟩ := hx (G.σ a)
  refine ⟨p, ?_, hp1, fun z => by rw [hpe, map_inv, Point.inv_eval]⟩
  have he := Point.inv_eval (1 : G.Point K) a
  rw [inv_one, Point.one_eval, Point.one_eval, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply] at he
  exact hp0.trans he.symm

private def risingOrder2 {r : ℕ} (T : G.Torus r) (η : Lattice r) : Subgroup (G.Point K) where
  carrier := {x | CollapsesOrder2 T η x}
  one_mem' a := ⟨C (G.ε a), eval_C, Polynomial.coeff_C_succ, fun z => by
    rw [map_one, Point.one_eval, Algebra.algebraMap_self_apply, eval_C]⟩
  mul_mem' := collapsesOrder2_mul
  inv_mem' := collapsesOrder2_inv

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem risingOrder2_normal {r : ℕ} (T : G.Torus r) (η : Lattice r) :
    Hull.Normalizes T.τ.range (risingOrder2 T η) := by
  intro t ht g hg a
  obtain ⟨p, hp0, hp1, hpe⟩ := hg ((conjugate t⁻¹).pull a)
  refine ⟨p, hp0.trans (Hom.counit _ _), hp1, fun z => ?_⟩
  rw [hpe, ← Hom.point_eval, conjugate_at, inv_inv, map_mul, map_mul, map_inv,
    T.flow_fixed _ _ ht]

private theorem torus_inter_rising_bot (F : G.Flag) (η : F.Y) :
    F.T.τ.range ⊓ F.T.rising η = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨t, rfl⟩, hu⟩
  change F.T.τ t = 1
  obtain ⟨n, hn⟩ := F.T.rising_unipotent hu
  have hchar_pow (a : F.P) (m : ℕ) : character a (t ^ m) = character a t ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero, character_one]
    | succ m ih => rw [pow_succ, pow_succ, character_mul, ih]
  have ht1 : t = 1 := by
    apply Lattice.character_separates_points
    intro a
    rw [character_one]
    apply Units.ext
    apply iterateFrobenius_inj K 2 n
    rw [iterateFrobenius_def, iterateFrobenius_def, Units.val_one, one_pow,
      ← Units.val_pow_eq_pow_val, ← hchar_pow, ← F.T.charLift_eval, map_pow, hn,
      Point.one_eval, Algebra.algebraMap_self_apply, F.T.charLift_origin]
  rw [ht1, map_one]

private theorem rising_subgroup_le_of_roots (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {p : d.RootGroups} (hs : p.RootSpaces)
    {U H_U : Subgroup (G.Point K)}
    (hU_le : U ≤ F.T.rising d.twiceRho)
    (hU_norm : Hull.Normalizes F.T.τ.range U)
    (hH_norm : Hull.Normalizes F.T.τ.range H_U)
    (hH_le : H_U ≤ U)
    (hroots : ∀ a : F.P, ∀ ha : a ∈ d.roots,
      (∃ v ∈ subgroupLie (F.T.τ.range ⊔ U), v ≠ 0 ∧ F.T.Weight a v) →
      ∀ x : K, (p.root a ha).plus.u x ∈ H_U) :
    U ≤ H_U := by
  let := red.domain
  obtain ⟨rank, _⟩ := root_structure K G red F d
  let B := F.T.τ.range ⊔ U
  let H := F.T.τ.range ⊔ H_U
  have hB_conn : G.Connected (B : Set (G.Point K)) :=
    Hull.connected_sup F.T.connected_points
      (F.T.contracted_connected U.one_mem hU_norm hU_le)
  have hT_le : F.T.τ.range ≤ B ⊓ H := le_inf le_sup_left le_sup_left
  have hBH : B ≤ H := by
    apply F.T.generate hB_conn hT_le rank.central
    intro a ha0 v hv hv0 hw
    have hB_plus : B ≤ F.plus := by
      rw [(d.halves red).1]
      exact sup_le (F.T.torus_half _) (hU_le.trans (F.T.rising_half _))
    have ha : a ∈ d.roots := (d.positive a).mpr ⟨ha0, v, Hull.lie_le hB_plus hv, hv0, hw⟩
    obtain ⟨c, hv_eq⟩ := hs.plus a ha v hw
    rw [hv_eq]
    have hu_in : ∀ x : K, (p.root a ha).plus.u x ∈ B ⊓ H := fun x =>
      ⟨(le_sup_right : U ≤ B) (hH_le (hroots a ha ⟨v, hv, hv0, hw⟩ x)),
       (le_sup_right : H_U ≤ H) (hroots a ha ⟨v, hv, hv0, hw⟩ x)⟩
    exact (p.root a ha).plus.velocity hu_in c
  intro u hu
  have huH : u ∈ H := hBH ((le_sup_right : U ≤ B) hu)
  change u ∈ ((F.T.τ.range ⊔ H_U : Subgroup (G.Point K)) : Set (G.Point K)) at huH
  rw [hH_norm.product] at huH
  obtain ⟨t, ht, h, hh, rfl⟩ := huH
  have ht_ris : t ∈ F.T.τ.range ⊓ F.T.rising d.twiceRho :=
    ⟨ht, by
      have hprod : t * h * h⁻¹ = t := mul_inv_cancel_right t h
      rw [← hprod]
      exact (F.T.rising d.twiceRho).mul_mem (hU_le hu)
        ((F.T.rising d.twiceRho).inv_mem (hU_le (hH_le hh)))⟩
  rw [torus_inter_rising_bot F d.twiceRho, Subgroup.mem_bot] at ht_ris
  change t * h ∈ H_U
  rw [ht_ris, one_mul]
  exact hh

/-- The curve `γ : G.Point K[X]` extending `z ↦ F.T.flow η z u` for `u ∈ F.T.rising η`,
and its first-order commutator identity `ad x γ'(0)`. -/
private theorem rising_curve_jet {r : ℕ} (T : G.Torus r) (η : Lattice r)
    {u : G.Point K} (hu : u ∈ T.rising η) :
    ∃ γ : G.Point K[X],
      (∀ a : A, (γ.eval a).eval 0 = G.ε a) ∧
      (∀ (z : Kˣ) (a : A), (γ.eval a).eval (z : K) = (T.flow η z u).eval a) ∧
      (∃ v : G.lie,
        (∀ a : A, v.val.lin a = (γ.eval a).coeff 1) ∧
        (∀ (x : G.lie) (a : A),
          (G.adj γ (G.scalarLie K[X] x) a).coeff 1 = (G.model.ad x v).val.lin a)) := by
  choose P hP0 hPe using fun a : A => (show T.Collapses η u from hu) a
  have hP_ext (a : A) (q : K[X]) (hq : ∀ z : Kˣ, q.eval (z : K) = (T.flow η z u).eval a) :
      q = P a := by
    apply sub_eq_zero.mp
    apply poly_units_ext
    intro z
    rw [eval_sub, hq, hPe, sub_self, eval_zero]
  let ev : A →ₐ[K] K[X] := {
    toFun := P
    map_one' := (hP_ext 1 1 fun z => by rw [eval_one, map_one (T.flow η z u).eval]).symm
    map_mul' := fun a b => (hP_ext (a * b) (P a * P b) fun z => by
      rw [eval_mul, hPe, hPe, map_mul]).symm
    map_zero' := (hP_ext 0 0 fun z => by rw [eval_zero, map_zero (T.flow η z u).eval]).symm
    map_add' := fun a b => (hP_ext (a + b) (P a + P b) fun z => by
      rw [eval_add, hPe, hPe, map_add]).symm
    commutes' := fun c => (hP_ext (algebraMap K A c) (C c) fun z => by
      rw [eval_C, AlgHom.commutes, Algebra.algebraMap_self_apply]).symm }
  let γ : G.Point K[X] := ⟨ev⟩
  have hder : DerivesAt (1 : G.Point K) ((Polynomial.lcoeff K 1).comp ev.toLinearMap) := by
    intro a b
    change (P (a * b)).coeff 1 = G.ε a * (P b).coeff 1 + G.ε b * (P a).coeff 1
    have hmul : P (a * b) = P a * P b := ev.map_mul a b
    rw [hmul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_eq_eval_zero,
      hP0 a, hP0 b, mul_comm ((P a).coeff 1)]
  let v : G.lie := ⟨Dual.ofLin G ((Polynomial.lcoeff K 1).comp ev.toLinearMap), hder⟩
  refine ⟨γ, hP0, fun z a => hPe a z, v, fun _ => rfl, fun x a => ?_⟩
  let f := Symbol.Jets.cut K (B := K) 3
  let g : G.Point (Local.Jet.CoeffRing K) := Point.extend f γ
  have h₀ : Local.Jet.term G 0 g.eval.toLinearMap = 1 := by
    apply Dual.ext
    intro b
    change Local.Jet.component 0 (Symbol.Jets.cut K 3 (P b)) = G.ε b
    rw [Local.Jet.component_cut, Fin.val_zero, coeff_zero_eq_eval_zero, hP0 b]
  have h₁ : Local.Jet.term G 1 g.eval.toLinearMap = v.val := by
    apply Dual.ext
    intro b
    change Local.Jet.component 1 (Symbol.Jets.cut K 3 (P b)) = (P b).coeff 1
    rw [Local.Jet.component_cut]
    rfl
  have hmap : f.toLinearMap.comp (G.adj γ (G.scalarLie K[X] x)) =
      G.adj g (G.scalarLie (Local.Jet.CoeffRing K) x) := by
    rw [G.adj_extend]
    have hsc : f.toLinearMap.comp (G.scalarLie K[X] x) =
        G.scalarLie (Local.Jet.CoeffRing K) x := by
      ext b; exact f.commutes _
    rw [hsc]
  have he : (G.adj γ (G.scalarLie K[X] x) a).coeff 1 =
      (Local.Jet.term G 1 (G.adj g (G.scalarLie (Local.Jet.CoeffRing K) x))).lin a := by
    change _ = Local.Jet.component 1 (G.adj g (G.scalarLie (Local.Jet.CoeffRing K) x) a)
    rw [← hmap, LinearMap.comp_apply]
    change _ = Local.Jet.component 1 (Symbol.Jets.cut K 3 (G.adj γ (G.scalarLie K[X] x) a))
    rw [Local.Jet.component_cut]
    rfl
  rw [he, (Local.Jet.adj_terms G g h₀ x).2, h₁, G.model_ad]

/-- Unipotent subgroup centralizing all coroots in `C_done`. -/
private def uCentral (F : G.Flag) (d : F.Data) (C_done : Finset F.P) : Subgroup (G.Point K) where
  carrier := {u | u ∈ F.T.rising d.twiceRho ∧
    ∀ b ∈ C_done, ∀ z : Kˣ, F.T.flow (d.coroot b) z u = u}
  one_mem' := ⟨(F.T.rising d.twiceRho).one_mem, fun _ _ _ => map_one _⟩
  mul_mem' := fun hx hy => ⟨(F.T.rising d.twiceRho).mul_mem hx.1 hy.1, fun b hb z => by
    rw [map_mul, hx.2 b hb z, hy.2 b hb z]⟩
  inv_mem' := fun hx => ⟨(F.T.rising d.twiceRho).inv_mem hx.1, fun b hb z => by
    rw [map_inv, hx.2 b hb z]⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem uCentral_normal (F : G.Flag) (d : F.Data) (C_done : Finset F.P) :
    Hull.Normalizes F.T.τ.range (uCentral F d C_done) := by
  rintro _ ⟨t, rfl⟩ u ⟨hu, hfix⟩
  refine ⟨torus_normalizes_rising F d.twiceRho t hu, fun b hb z => ?_⟩
  rw [map_mul, map_mul, map_inv, F.T.flow_fixed _ _ ⟨t, rfl⟩, hfix b hb z]

omit [CharP K 2] [Algebra.FiniteType K A] in
private theorem uCentral_lie_perp (F : G.Flag) (d : F.Data) (C_done : Finset F.P)
    {v : G.lie} (hv : v ∈ subgroupLie (F.T.τ.range ⊔ uCentral F d C_done))
    {a : F.P} (hv0 : v ≠ 0) (hw : F.T.Weight a v) :
    ∀ b ∈ C_done, Lattice.pair a (d.coroot b) = 0 := by
  intro b hb
  apply powers_separate (K := K)
  intro z
  have hfix : localAd (F.T.τ (cocharacter (d.coroot b) z)) v = v := by
    apply Subtype.ext
    apply Dual.ext
    intro x
    change v.val.lin ((conjugate (F.T.τ (cocharacter (d.coroot b) z))⁻¹).pull x) = v.val.lin x
    rw [← sub_eq_zero, ← map_sub]
    apply hv
    intro g hg
    change g ∈ ((F.T.τ.range ⊔ uCentral F d C_done : Subgroup (G.Point K)) : Set (G.Point K)) at hg
    rw [(uCentral_normal F d C_done).product] at hg
    obtain ⟨t, ht, u, hu, rfl⟩ := hg
    rw [map_sub, ← Hom.point_eval]
    change (F.T.flow (d.coroot b) z (t * u)).eval x - (t * u).eval x = 0
    rw [map_mul, F.T.flow_fixed _ _ ht, hu.2 b hb z, sub_self]
  rw [hw, character_pair] at hfix
  exact Units.ext (smul_left_injective K hv0 (hfix.trans (one_smul K v).symm))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem normalizes_sup {H N₁ N₂ : Subgroup (G.Point K)}
    (h₁ : Hull.Normalizes H N₁) (h₂ : Hull.Normalizes H N₂) :
    Hull.Normalizes H (N₁ ⊔ N₂) := by
  intro s hs x hx
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact (le_sup_left : N₁ ≤ N₁ ⊔ N₂) (h₁ s hs y hy)
    · exact (le_sup_right : N₂ ≤ N₁ ⊔ N₂) (h₂ s hs y hy)
  | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | mul x₁ x₂ _ _ hx₁ hx₂ =>
    have hconj : s * (x₁ * x₂) * s⁻¹ = (s * x₁ * s⁻¹) * (s * x₂ * s⁻¹) := by group
    rw [hconj]; exact Subgroup.mul_mem _ hx₁ hx₂
  | inv x₁ _ hx₁ =>
    have hconj : s * x₁⁻¹ * s⁻¹ = (s * x₁ * s⁻¹)⁻¹ := by group
    rw [hconj]; exact Subgroup.inv_mem _ hx₁

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem normalizes_self_torus (F : G.Flag) :
    Hull.Normalizes F.T.τ.range F.T.τ.range := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  exact ⟨y, rfl⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem adj_add {R : Type} [CommRing R] [Algebra K R]
    (g : G.Point R) (u v : A →ₗ[K] R) :
    G.adj g (u + v) = G.adj g u + G.adj g v := by
  have hpr : ∀ (f u₁ u₂ : A →ₗ[K] R) (t : TensorProduct K A A),
      pair f (u₁ + u₂) t = pair f u₁ t + pair f u₂ t := by
    intro f u₁ u₂ t
    induction t using TensorProduct.inductionOn with
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]; ring
    | tmul a b => simp only [pair_tmul, LinearMap.add_apply, mul_add]
  have hpl : ∀ (u₁ u₂ f : A →ₗ[K] R) (t : TensorProduct K A A),
      pair (u₁ + u₂) f t = pair u₁ f t + pair u₂ f t := by
    intro u₁ u₂ f t
    induction t using TensorProduct.inductionOn with
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]; ring
    | tmul a b => simp only [pair_tmul, LinearMap.add_apply, add_mul]
  have hcr : G.conv (g⁻¹).eval.toLinearMap (u + v) =
      G.conv (g⁻¹).eval.toLinearMap u + G.conv (g⁻¹).eval.toLinearMap v :=
    LinearMap.ext fun b => hpr _ _ _ (G.Δ b)
  ext b
  change G.conv (G.conv (g⁻¹).eval.toLinearMap (u + v)) g.eval.toLinearMap b = _
  rw [hcr]
  exact hpl _ _ _ (G.Δ b)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
private theorem adj_smul {R : Type} [CommRing R] [Algebra K R]
    (g : G.Point R) (q : R) (u : A →ₗ[K] R) :
    G.adj g (q • u) = q • G.adj g u := by
  have hpr : ∀ (f v : A →ₗ[K] R) (t : TensorProduct K A A),
      pair f (q • v) t = q * pair f v t := by
    intro f v t
    induction t using TensorProduct.inductionOn with
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]; ring
    | tmul a b => simp only [pair_tmul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hpl : ∀ (v f : A →ₗ[K] R) (t : TensorProduct K A A),
      pair (q • v) f t = q * pair v f t := by
    intro v f t
    induction t using TensorProduct.inductionOn with
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]; ring
    | tmul a b => simp only [pair_tmul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hcr : G.conv (g⁻¹).eval.toLinearMap (q • u) =
      q • G.conv (g⁻¹).eval.toLinearMap u :=
    LinearMap.ext fun b => hpr _ _ (G.Δ b)
  ext b
  change G.conv (G.conv (g⁻¹).eval.toLinearMap (q • u)) g.eval.toLinearMap b = _
  rw [hcr]
  exact hpl _ _ (G.Δ b)

/-- Step 1 of the cascade stabilizer induction: factor `u ∈ uCentral C_done` as `u₁ * u₀`
with `u₁` contracted by `a^∨` and `u₀` fixing `f = p.vectors a` and preserving `Stationary`. -/
private theorem stabilizer_X_factor (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {p : d.RootGroups} (hs : p.RootSpaces)
    {S C_done : Finset F.P} {a : F.P} (g : d.Grade S a)
    (hS_eq : S = d.roots.filter (fun β => ∀ b ∈ C_done, Lattice.pair β (d.coroot b) = 0))
    (hperp_eq : d.perp S a =
      d.roots.filter (fun β => ∀ b ∈ insert a C_done, Lattice.pair β (d.coroot b) = 0))
    {u : G.Point K} (hu : u ∈ uCentral F d C_done) :
    ∃ u₁ ∈ uCentral F d C_done ⊓ F.T.rising (d.coroot a),
      ∃ u₀ ∈ uCentral F d (insert a C_done),
        u = u₁ * u₀ ∧
        localAd u₀ (p.vectors a) = p.vectors a ∧
        (∀ W : G.lie, Grade.Stationary (p.root a g.root) W →
          Grade.Stationary (p.root a g.root) (localAd u₀ W)) := by
  let U₁ : Subgroup (G.Point K) := uCentral F d C_done ⊓ F.T.rising (d.coroot a)
  let U₀ : Subgroup (G.Point K) := uCentral F d (insert a C_done)
  have hU₀_le : U₀ ≤ uCentral F d C_done := fun _ hx =>
    ⟨hx.1, fun b hb z => hx.2 b (Finset.mem_insert_of_mem hb) z⟩
  have hU₀_norm_U₁ : Hull.Normalizes U₀ U₁ := by
    intro u₀ hu₀ u₁ hu₁
    refine ⟨(uCentral F d C_done).mul_mem ((uCentral F d C_done).mul_mem (hU₀_le hu₀) hu₁.1)
      ((uCentral F d C_done).inv_mem (hU₀_le hu₀)), ?_⟩
    intro x
    obtain ⟨q, hq0, hqe⟩ := (show F.T.Collapses (d.coroot a) u₁ from hu₁.2)
      ((conjugate u₀⁻¹).pull x)
    refine ⟨q, hq0.trans (Hom.counit _ _), fun z => ?_⟩
    rw [hqe, ← Hom.point_eval, conjugate_at, inv_inv, map_mul, map_mul, map_inv,
      hu₀.2 a (Finset.mem_insert_self _ _) z]
  have hU₁_norm : Hull.Normalizes F.T.τ.range U₁ := fun s hs' u₁ hu₁ =>
    ⟨uCentral_normal F d C_done s hs' u₁ hu₁.1,
     F.T.rising_normal (d.coroot a) s hs' u₁ hu₁.2⟩
  have hU₀_norm : Hull.Normalizes F.T.τ.range U₀ := uCentral_normal F d (insert a C_done)
  have hH_norm : Hull.Normalizes F.T.τ.range (U₁ ⊔ U₀) :=
    normalizes_sup hU₁_norm hU₀_norm
  have hu_mem_sup : u ∈ U₁ ⊔ U₀ := by
    refine rising_subgroup_le_of_roots red F d hs
      (U := uCentral F d C_done) (H_U := U₁ ⊔ U₀)
      (fun _ hx => hx.1) (uCentral_normal F d C_done) hH_norm
      (sup_le inf_le_left hU₀_le) ?_ hu
    intro β hβ ⟨v, hv, hv0, hw⟩ x
    have hβS : β ∈ S := by
      rw [hS_eq]
      exact Finset.mem_filter.mpr ⟨hβ, uCentral_lie_perp F d C_done hv hv0 hw⟩
    have hβ_in_C : (p.root β hβ).plus.u x ∈ uCentral F d C_done := by
      refine ⟨((p.root β hβ).plus.contracted _ (hs.support.positive β hβ) x).rising,
        fun b hb z => ?_⟩
      have hβS' : β ∈ d.roots.filter (fun β => ∀ b ∈ C_done, Lattice.pair β (d.coroot b) = 0) :=
        hS_eq ▸ hβS
      rw [F.T.flow_eq, (p.root β hβ).plus.scales, character_pair,
        (Finset.mem_filter.mp hβS').2 b hb, zpow_zero, Units.val_one, one_mul]
    have hnonneg := g.nonneg hβS
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · refine (le_sup_right : U₀ ≤ U₁ ⊔ U₀) ⟨hβ_in_C.1, fun b hb z => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · rw [F.T.flow_eq, (p.root β hβ).plus.scales, character_pair, ← h0, zpow_zero,
          Units.val_one, one_mul]
      · exact hβ_in_C.2 b hb' z
    · exact (le_sup_left : U₁ ≤ U₁ ⊔ U₀) ⟨hβ_in_C, ((p.root β hβ).plus.contracted _ hpos x).rising⟩
  have hu_fact : ∃ u₁ ∈ U₁, ∃ u₀ ∈ U₀, u = u₁ * u₀ := by
    have hmem : u ∈ ((U₀ ⊔ U₁ : Subgroup (G.Point K)) : Set (G.Point K)) := by
      rw [sup_comm]; exact hu_mem_sup
    rw [hU₀_norm_U₁.product] at hmem
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := hmem
    refine ⟨u₀ * u₁ * u₀⁻¹, hU₀_norm_U₁ u₀ hu₀ u₁ hu₁, u₀, hu₀, by group⟩
  obtain ⟨u₁, hu₁, u₀, hu₀, rfl⟩ := hu_fact
  let P_set : Set (G.Point K) :=
    {y | ∃ β, ∃ hβ : β ∈ d.roots, β ∈ d.perp S a ∧ ∃ x : K, (p.root β hβ).plus.u x = y}
  let P_grp : Subgroup (G.Point K) := Subgroup.closure P_set
  have hP_le : P_grp ≤ U₀ := by
    refine (Subgroup.closure_le U₀).mpr ?_
    rintro _ ⟨β, hβ, hβp, x, rfl⟩
    refine ⟨((p.root β hβ).plus.contracted _ (hs.support.positive β hβ) x).rising,
      fun b hb z => ?_⟩
    have hβp' : β ∈ d.roots.filter (fun β => ∀ b ∈ insert a C_done, Lattice.pair β (d.coroot b) = 0) :=
      hperp_eq ▸ hβp
    rw [F.T.flow_eq, (p.root β hβ).plus.scales, character_pair,
      (Finset.mem_filter.mp hβp').2 b hb, zpow_zero, Units.val_one, one_mul]
  have hP_norm : Hull.Normalizes F.T.τ.range P_grp := by
    rintro _ ⟨s, rfl⟩ y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨β, hβ, hβp, x, rfl⟩ := hy
      rw [(p.root β hβ).plus.scales]
      exact Subgroup.subset_closure ⟨β, hβ, hβp, _, rfl⟩
    | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
    | mul y₁ y₂ _ _ hy₁ hy₂ =>
      have hconj : F.T.τ s * (y₁ * y₂) * (F.T.τ s)⁻¹ =
          (F.T.τ s * y₁ * (F.T.τ s)⁻¹) * (F.T.τ s * y₂ * (F.T.τ s)⁻¹) := by group
      rw [hconj]; exact Subgroup.mul_mem _ hy₁ hy₂
    | inv y₁ _ hy₁ =>
      have hconj : F.T.τ s * y₁⁻¹ * (F.T.τ s)⁻¹ = (F.T.τ s * y₁ * (F.T.τ s)⁻¹)⁻¹ := by group
      rw [hconj]; exact Subgroup.inv_mem _ hy₁
  have hu₀_in_P : u₀ ∈ P_grp := by
    refine rising_subgroup_le_of_roots red F d hs
      (U := U₀) (H_U := P_grp)
      (fun _ hx => hx.1) hU₀_norm hP_norm hP_le ?_ hu₀
    intro β hβ ⟨v, hv, hv0, hw⟩ x
    have hβp : β ∈ d.perp S a := by
      rw [hperp_eq]
      exact Finset.mem_filter.mpr ⟨hβ, uCentral_lie_perp F d (insert a C_done) hv hv0 hw⟩
    exact Subgroup.subset_closure ⟨β, hβ, hβp, x, rfl⟩
  have hP_f (y : G.Point K) (hy : y ∈ P_grp) : localAd y (p.vectors a) = p.vectors a := by
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨β, hβ, hβp, x, rfl⟩ := hz
      exact g.perp_bottom hβp (p.root β hβ).plus (p.vectors_weight g.root) x
    | one => exact localAd_one _
    | mul y₁ y₂ _ _ h₁ h₂ => rw [localAd_mul, h₂, h₁]
    | inv y₁ _ h₁ =>
      have h2 := congrArg (localAd y₁⁻¹) h₁
      rw [← localAd_mul, inv_mul_cancel, localAd_one] at h2
      exact h2.symm
  have hu₀_f : localAd u₀ (p.vectors a) = p.vectors a := hP_f u₀ hu₀_in_P
  have hP_stat (y : G.Point K) (hy : y ∈ P_grp) :
      (∀ W', Grade.Stationary (p.root a g.root) W' →
        Grade.Stationary (p.root a g.root) (localAd y W')) ∧
      (∀ W', Grade.Stationary (p.root a g.root) W' →
        Grade.Stationary (p.root a g.root) (localAd y⁻¹ W')) := by
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨β, hβ, hβp, x, rfl⟩ := hz
      refine ⟨fun W' hW' => g.perp_preserves (p.root a g.root) hβp (p.root β hβ).plus hW' x,
        fun W' hW' => ?_⟩
      rw [(p.root β hβ).plus.involution x]
      exact g.perp_preserves (p.root a g.root) hβp (p.root β hβ).plus hW' x
    | one =>
      exact ⟨fun W' hW' => by rw [localAd_one]; exact hW',
        fun W' hW' => by rw [inv_one, localAd_one]; exact hW'⟩
    | mul z₁ z₂ _ _ hz₁ hz₂ =>
      exact ⟨fun W' hW' => by rw [localAd_mul]; exact hz₁.1 _ (hz₂.1 _ hW'),
        fun W' hW' => by rw [mul_inv_rev, localAd_mul]; exact hz₂.2 _ (hz₁.2 _ hW')⟩
    | inv z₁ _ hz₁ =>
      exact ⟨hz₁.2, fun W' hW' => by rw [inv_inv]; exact hz₁.1 _ hW'⟩
  exact ⟨u₁, hu₁, u₀, hu₀, rfl, hu₀_f, (hP_stat u₀ hu₀_in_P).1⟩

/-- Step 2 of the cascade stabilizer induction: if `u₁ ∈ uCentral C_done ⊓ rising (coroot a)`
maps `c • f + Y'` to `f + X'` (with `Y', X'` stationary), then `c = 1`, `u₁ = 1`, `Y' = X'`. -/
private theorem stabilizer_X_step (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {p : d.RootGroups} (hs : p.RootSpaces)
    {S C_done : Finset F.P} {a : F.P} (g : d.Grade S a)
    (hS_eq : S = d.roots.filter (fun β => ∀ b ∈ C_done, Lattice.pair β (d.coroot b) = 0))
    {u₁ : G.Point K} (hu₁ : u₁ ∈ uCentral F d C_done ⊓ F.T.rising (d.coroot a))
    {c : K} {Y' X' : G.lie}
    (hY'_stat : Grade.Stationary (p.root a g.root) Y')
    (hX'_stat : Grade.Stationary (p.root a g.root) X')
    (heq_step : localAd u₁ (c • p.vectors a + Y') = p.vectors a + X') :
    c = 1 ∧ u₁ = 1 ∧ Y' = X' := by
  let f : G.lie := p.vectors a
  have hf_wt : F.T.Weight (-a) f := p.vectors_weight g.root
  have hf_ne : f ≠ 0 := by
    rw [show f = p.vectors a from rfl, p.vectors_eq g.root]
    exact hs.minus_nonzero g.root
  obtain ⟨γ, hγ0, hγe, v₁, hv₁_lin, hv₁_ad⟩ := rising_curve_jet F.T (d.coroot a) hu₁.2
  have hpoly_eq (b : A) :
      G.adj γ (G.scalarLie K[X] f + (Polynomial.X : K[X]) ^ 2 • G.scalarLie K[X] X') b =
        C (c * f.val.lin b) + Polynomial.X ^ 2 * C (Y'.val.lin b) := by
    apply sub_eq_zero.mp
    apply poly_units_ext
    intro z
    rw [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_C]
    have hγz : Point.specializeAt (z : K) γ = F.T.flow (d.coroot a) z u₁ := by
      apply Point.ext; apply AlgHom.ext; intro w
      rw [Point.specializeAt_eval, hγe z w]
    have hflow_f : localAd (F.T.τ (cocharacter (d.coroot a) z)) f =
        ((z ^ (-2 : ℤ) : Kˣ) : K) • f := by
      rw [hf_wt, character_pair, neg_pair, g.two]
    have hflow_mid : ∀ w ∈ d.middle a,
        localAd (F.T.τ (cocharacter (d.coroot a) z)) w = w := by
      intro w hw
      rw [← d.adSplit.sum_proj w, map_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      by_cases hβ0 : Lattice.pair β (d.coroot a) = 0
      · change localAd (F.T.τ (cocharacter (d.coroot a) z)) (d.weightProj β w) = d.weightProj β w
        rw [d.weightProj_weight β w, character_pair, hβ0, zpow_zero, Units.val_one, one_smul]
      · rw [show d.adSplit.proj β w = 0 from hw β hβ0, map_zero]
    have hconj_eq : localAd (F.T.flow (d.coroot a) z u₁)⁻¹ (f + (z : K) ^ 2 • X') =
        c • f + (z : K) ^ 2 • Y' := by
      apply (localAdEquiv (F.T.flow (d.coroot a) z u₁)).injective
      change localAd (F.T.flow (d.coroot a) z u₁)
          (localAd (F.T.flow (d.coroot a) z u₁)⁻¹ (f + (z : K) ^ 2 • X')) =
        localAd (F.T.flow (d.coroot a) z u₁) (c • f + (z : K) ^ 2 • Y')
      rw [← localAd_mul, mul_inv_cancel, localAd_one]
      have hstep_z := congrArg (fun w => ((z : K) ^ 2) • localAd (F.T.τ (cocharacter (d.coroot a) z)) w) heq_step
      change ((z : K) ^ 2) • localAd (F.T.τ (cocharacter (d.coroot a) z)) (localAd u₁ (c • f + Y')) =
        ((z : K) ^ 2) • localAd (F.T.τ (cocharacter (d.coroot a) z)) (f + X') at hstep_z
      rw [← localAd_mul, show F.T.τ (cocharacter (d.coroot a) z) * u₁ =
          F.T.flow (d.coroot a) z u₁ * F.T.τ (cocharacter (d.coroot a) z) by
            rw [F.T.flow_eq]; group,
        localAd_mul] at hstep_z
      simp only [map_add, map_smul, hflow_f, hflow_mid Y' hY'_stat.1,
        hflow_mid X' hX'_stat.1, smul_add] at hstep_z
      have hzz : (z : K) ^ 2 * ((z ^ (-2 : ℤ) : Kˣ) : K) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
        simp
      have hzz1 : ((z : K) ^ 2) • ((z ^ (-2 : ℤ) : Kˣ) : K) • f = f := by
        rw [smul_smul, hzz, one_smul]
      have hzz' : c * ((z ^ (-2 : ℤ) : Kˣ) : K) * (z : K) ^ 2 = c := by
        rw [mul_assoc, mul_comm ((z ^ (-2 : ℤ) : Kˣ) : K), hzz, mul_one]
      rw [hzz1, smul_comm ((z : K) ^ 2) c, smul_comm ((z : K) ^ 2) ((z ^ (-2 : ℤ) : Kˣ) : K),
        ← map_smul, ← map_smul, ← map_smul, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul,
        hzz'] at hstep_z
      simp only [map_smul] at hstep_z
      simp only [map_add, map_smul]
      exact hstep_z.symm
    have hev_adj : (G.adj γ (G.scalarLie K[X] f + (Polynomial.X : K[X]) ^ 2 • G.scalarLie K[X] X') b).eval (z : K) =
        (localAd (F.T.flow (d.coroot a) z u₁)⁻¹ (f + (z : K) ^ 2 • X')).val.lin b := by
      let eZ := Arc.atScalar K (z : K)
      have h1 := LinearMap.congr_fun (G.adj_extend γ
        (G.scalarLie K[X] f + (Polynomial.X : K[X]) ^ 2 • G.scalarLie K[X] X') eZ) b
      have h2 : Point.extend eZ γ = F.T.flow (d.coroot a) z u₁ := hγz
      have h3 : eZ.toLinearMap.comp (G.scalarLie K[X] f + (Polynomial.X : K[X]) ^ 2 • G.scalarLie K[X] X') =
          (f + (z : K) ^ 2 • X').val.lin := by
        ext w
        change Arc.atScalar K (z : K) (C (f.val.lin w) + Polynomial.X ^ 2 * C (X'.val.lin w)) =
          f.val.lin w + (z : K) ^ 2 * X'.val.lin w
        simp [Arc.atScalar_eval]
        ring
      rw [h2, h3] at h1
      have hbase : base K (F.T.flow (d.coroot a) z u₁) = F.T.flow (d.coroot a) z u₁ :=
        Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
      have h4 := LinearMap.congr_fun (G.adj_base (F.T.flow (d.coroot a) z u₁)
        (f + (z : K) ^ 2 • X').val.lin) b
      rw [hbase] at h4
      have h5 : (localAd (F.T.flow (d.coroot a) z u₁)⁻¹ (f + (z : K) ^ 2 • X')).val.lin b =
          ((f + (z : K) ^ 2 • X').val.lin.comp
            (conjugate (F.T.flow (d.coroot a) z u₁)).pull.toLinearMap) b := by
        change (f + (z : K) ^ 2 • X').val.lin
          ((conjugate ((F.T.flow (d.coroot a) z u₁)⁻¹)⁻¹).pull b) = _
        rw [inv_inv]
        rfl
      exact h1.trans (h4.trans h5.symm)
    rw [hev_adj, hconj_eq]
    change (c * f.val.lin b + (z : K) ^ 2 * Y'.val.lin b) - _ = 0
    ring
  have hc1 : c = 1 := by
    have h0 : f = c • f := by
      apply Subtype.ext
      apply Dual.ext
      intro b
      have hb := congrArg (Polynomial.eval 0) (hpoly_eq b)
      rw [eval_add, eval_mul, eval_pow, eval_X, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
        eval_C] at hb
      have hev0 : (G.adj γ (G.scalarLie K[X] f + (Polynomial.X : K[X]) ^ 2 • G.scalarLie K[X] X') b).eval 0 =
          f.val.lin b := by
        let e0 := Arc.atScalar K (0 : K)
        have h1 := LinearMap.congr_fun (G.adj_extend γ
          (G.scalarLie K[X] f + (Polynomial.X : K[X]) ^ 2 • G.scalarLie K[X] X') e0) b
        have hγ_zero : Point.extend e0 γ = 1 := by
          apply Point.ext; apply AlgHom.ext; intro w
          rw [Point.extend_eval]
          change (γ.eval w).eval 0 = (1 : G.Point K).eval w
          rw [hγ0 w, Point.one_eval, Algebra.algebraMap_self_apply]
        have h3 : e0.toLinearMap.comp (G.scalarLie K[X] f + (Polynomial.X : K[X]) ^ 2 • G.scalarLie K[X] X') =
            f.val.lin := by
          ext w
          change Arc.atScalar K (0 : K) (C (f.val.lin w) + Polynomial.X ^ 2 * C (X'.val.lin w)) =
            f.val.lin w
          simp [Arc.atScalar_eval]
        rw [hγ_zero, h3, G.adj_one] at h1
        exact h1
      rw [hev0] at hb
      exact hb
    exact smul_left_injective K hf_ne (h0.symm.trans (one_smul K f).symm)
  have hv₁_ad0 : G.model.ad f v₁ = 0 := by
    apply Subtype.ext
    apply Dual.ext
    intro b
    have hb := congrArg (fun q : K[X] => q.coeff 1) (hpoly_eq b)
    rw [adj_add, LinearMap.add_apply, adj_smul, LinearMap.smul_apply, Polynomial.coeff_add,
      Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add] at hb
    have hX2_0 : ∀ q : K[X], (Polynomial.X ^ 2 * q).coeff 1 = 0 := fun q => by
      rw [Polynomial.coeff_X_pow_mul']
      simp
    have hr : (Polynomial.X ^ 2 * C (Y'.val.lin b)).coeff 1 = 0 := hX2_0 _
    have hl : ((Polynomial.X : K[X]) ^ 2 • G.adj γ (G.scalarLie K[X] X') b).coeff 1 = 0 := hX2_0 _
    rw [hr, hl, add_zero] at hb
    rw [← hv₁_ad f b]
    exact hb
  have hv₁_mem : v₁ ∈ subgroupLie (uCentral F d C_done ⊓ F.T.rising (d.coroot a)) := by
    intro b hb
    rw [hv₁_lin b]
    have hP0 : γ.eval b = 0 := by
      apply poly_units_ext
      intro z
      rw [eval_zero, hγe z b]
      apply hb
      refine ⟨?_, ?_⟩
      · have h := uCentral_normal F d C_done _ ⟨cocharacter (d.coroot a) z, rfl⟩ u₁ hu₁.1
        rwa [← F.T.flow_eq] at h
      · have h := F.T.rising_normal (d.coroot a) _ ⟨cocharacter (d.coroot a) z, rfl⟩ u₁ hu₁.2
        rwa [← F.T.flow_eq] at h
    rw [hP0, Polynomial.coeff_zero]
  have hv₁_grade1 : ∀ z : Kˣ, localAd (F.T.τ (cocharacter (d.coroot a) z)) v₁ = (z : K) • v₁ := by
    intro z
    apply Subtype.ext
    apply Dual.ext
    intro b
    change v₁.val.lin ((conjugate (F.T.τ (cocharacter (d.coroot a) z))⁻¹).pull b) =
      (z : K) * v₁.val.lin b
    rw [hv₁_lin, hv₁_lin]
    have hcomp : γ.eval ((conjugate (F.T.τ (cocharacter (d.coroot a) z))⁻¹).pull b) =
        (γ.eval b).comp (C (z : K) * Polynomial.X) := by
      apply sub_eq_zero.mp
      apply poly_units_ext
      intro s
      rw [eval_sub, hγe s, eval_comp, eval_mul, eval_C, eval_X, ← Units.val_mul, hγe (z * s),
        ← Hom.point_eval]
      change (F.T.flow (d.coroot a) z (F.T.flow (d.coroot a) s u₁)).eval b -
        (F.T.flow (d.coroot a) (z * s) u₁).eval b = 0
      have hfl : F.T.flow (d.coroot a) z (F.T.flow (d.coroot a) s u₁) =
          F.T.flow (d.coroot a) (z * s) u₁ := by
        have hco : cocharacter (d.coroot a) (z * s) =
            cocharacter (d.coroot a) z * cocharacter (d.coroot a) s :=
          funext fun i => mul_zpow z s _
        rw [F.T.flow_eq, F.T.flow_eq, F.T.flow_eq, hco, map_mul]
        group
      rw [hfl, sub_self]
    rw [hcomp, Polynomial.comp_C_mul_X_coeff, pow_one, mul_comm]
  have hv₁_zero : v₁ = 0 := by
    apply d.weightProj_induction ⊥
    intro β
    change d.weightProj β v₁ = 0
    by_contra hnz
    have hwβ : F.T.Weight β (d.weightProj β v₁) := d.weightProj_weight β v₁
    have hβ_pair : Lattice.pair β (d.coroot a) = 1 := by
      apply sub_eq_zero.mp
      apply powers_separate (K := K)
      intro z
      have h1 := congrArg (d.weightProj β) (hv₁_grade1 z)
      rw [d.weightProj_torus, hwβ, character_pair, map_smul] at h1
      have hz : z ^ Lattice.pair β (d.coroot a) = z :=
        Units.ext (smul_left_injective K hnz h1)
      rw [zpow_sub, zpow_one, hz, mul_inv_cancel]
    have hβ0 : β ≠ 0 := fun h0 => by rw [h0, zero_pair] at hβ_pair; omega
    have hv_sup : v₁ ∈ subgroupLie (F.T.τ.range ⊔ uCentral F d C_done) :=
      Hull.lie_le (inf_le_left.trans le_sup_right) hv₁_mem
    have hβ_mem_sup : d.weightProj β v₁ ∈ subgroupLie (F.T.τ.range ⊔ uCentral F d C_done) := by
      refine subgroupLie_weightProj_mem F d (fun s g' hg' => ?_) β hv_sup
      exact normalizes_sup (normalizes_self_torus F) (uCentral_normal F d C_done)
        (F.T.τ s) ⟨s, rfl⟩ g' hg'
    have hB_plus : F.T.τ.range ⊔ uCentral F d C_done ≤ F.plus := by
      rw [(d.halves red).1]
      exact sup_le (F.T.torus_half _)
        ((show uCentral F d C_done ≤ F.T.rising d.twiceRho from fun _ hx => hx.1).trans
          (F.T.rising_half _))
    have hβ_root : β ∈ d.roots :=
      (d.positive β).mpr ⟨hβ0, d.weightProj β v₁, Hull.lie_le hB_plus hβ_mem_sup, hnz, hwβ⟩
    have hβS : β ∈ S := by
      rw [hS_eq]
      exact Finset.mem_filter.mpr ⟨hβ_root, uCentral_lie_perp F d C_done hβ_mem_sup hnz hwβ⟩
    have had0 : G.model.ad (d.weightProj β v₁) (p.root a g.root).minus.vector = 0 := by
      have hproj := congrArg (d.weightProj (-a + β)) hv₁_ad0
      rw [map_zero, d.weightProj_ad hf_wt, G.model.ad_symm,
        show f = (p.root a g.root).minus.vector from p.vectors_eq g.root] at hproj
      exact hproj
    exact g.lower_injective (p.root a g.root) hβS hβ_pair hwβ hnz had0
  let U₂ : Subgroup (G.Point K) := uCentral F d C_done ⊓ risingOrder2 F.T (d.coroot a)
  have hu₁_U₂ : u₁ ∈ U₂ := by
    refine ⟨hu₁.1, fun b => ⟨γ.eval b, hγ0 b, ?_, fun z => hγe z b⟩⟩
    rw [← hv₁_lin b, hv₁_zero]
    rfl
  let Ua : Subgroup (G.Point K) := {
    carrier := Set.range (p.root a g.root).plus.u
    one_mem' := ⟨0, (p.root a g.root).plus.zero⟩
    mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, (p.root a g.root).plus.add x y⟩
    inv_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, ((p.root a g.root).plus.involution x).symm⟩ }
  have hUa_norm : Hull.Normalizes F.T.τ.range Ua := by
    rintro _ ⟨s, rfl⟩ _ ⟨x, rfl⟩
    rw [(p.root a g.root).plus.scales]
    exact ⟨_, rfl⟩
  have hUa_le_U₂ : Ua ≤ U₂ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨((p.root a g.root).plus.contracted _ (hs.support.positive a g.root) x).rising,
      fun b hb z => ?_⟩, ?_⟩
    · have haS' : a ∈ d.roots.filter (fun β => ∀ b ∈ C_done, Lattice.pair β (d.coroot b) = 0) :=
        hS_eq ▸ g.high.1
      rw [F.T.flow_eq, (p.root a g.root).plus.scales, character_pair,
        (Finset.mem_filter.mp haS').2 b hb, zpow_zero, Units.val_one, one_mul]
    · intro w
      let q := ((p.root a g.root).plus.path.eval w).comp (C x * Polynomial.X ^ 2)
      refine ⟨q, ?_, ?_, fun z => ?_⟩
      · simp only [q, eval_comp, eval_mul, eval_C, eval_pow, eval_X,
          zero_pow (by decide : 2 ≠ 0), mul_zero, ← Point.specializeAt_eval,
          (p.root a g.root).plus.path_at, (p.root a g.root).plus.zero, Point.one_eval,
          Algebra.algebraMap_self_apply]
      · dsimp only [q]
        generalize ((p.root a g.root).plus.path.eval w) = poly
        induction poly using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => rw [Polynomial.add_comp, Polynomial.coeff_add, h₁, h₂, add_zero]
        | monomial m k =>
          rw [Polynomial.monomial_comp, mul_pow, ← pow_mul, ← C_pow, ← mul_assoc, ← C_mul,
            Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      · simp only [q, eval_comp, eval_mul, eval_C, eval_pow, eval_X,
          ← Point.specializeAt_eval, (p.root a g.root).plus.path_at]
        rw [F.T.flow_eq, (p.root a g.root).plus.scales, character_pair, g.two]
        simp [zpow_ofNat, mul_comm]
  have hU₂_norm : Hull.Normalizes F.T.τ.range U₂ := fun s hs' y hy =>
    ⟨uCentral_normal F d C_done s hs' y hy.1, risingOrder2_normal F.T (d.coroot a) s hs' y hy.2⟩
  have hu₁_Ua : u₁ ∈ Ua := by
    refine rising_subgroup_le_of_roots red F d hs
      (U := U₂) (H_U := Ua)
      (fun _ hx => hx.1.1) hU₂_norm hUa_norm hUa_le_U₂ ?_ hu₁_U₂
    intro β hβ ⟨v, hv, hv0, hw⟩ x
    have hβS : β ∈ S := by
      rw [hS_eq]
      refine Finset.mem_filter.mpr ⟨hβ, uCentral_lie_perp F d C_done ?_ hv0 hw⟩
      exact Hull.lie_le (sup_le_sup_left inf_le_left _) hv
    have hβ_eq : β = a := by
      by_contra hne
      have hlo := g.nonneg hβS
      have hhi := g.one hβS hne
      have hkill (i : F.P) (b : A) (hb : b ∈ F.T.testWeights.eig G.diagonal i)
          (hi_ge : -1 ≤ Lattice.pair i (d.coroot a)) (hi0 : i ≠ 0) :
          v.val.lin b = 0 := by
        apply hv
        intro y hy
        change y ∈ ((F.T.τ.range ⊔ U₂ : Subgroup (G.Point K)) : Set (G.Point K)) at hy
        rw [hU₂_norm.product] at hy
        obtain ⟨s, hsT, w, hwU₂, rfl⟩ := hy
        have hε0 : G.ε b = 0 := by
          obtain ⟨t', ht'⟩ := Lattice.separate (K := K) hi0
          have h1 := F.T.test_eig_iff.mp hb t'
          have h2 := congrArg (fun r : A => (1 : G.Point K).eval r) h1
          rw [G.diagonal_apply, map_smul, smul_eq_mul] at h2
          change ((conjugate (F.T.τ t')).point 1).eval b = _ at h2
          rw [map_one, Point.one_eval, Algebra.algebraMap_self_apply] at h2
          by_contra hnz
          rw [character_zero] at ht'
          exact ht' (Units.ext (mul_right_cancel₀ hnz ((one_mul _).trans h2).symm))
        obtain ⟨q, hq0, hq1, hqe⟩ := hwU₂.2 (G.regularL s⁻¹ b)
        have hflow_q (z : Kˣ) : q.eval (z : K) = (↑((z ^ Lattice.pair i (d.coroot a))⁻¹) : K) *
            (s * w).eval b := by
          calc
            q.eval (z : K) = (F.T.flow (d.coroot a) z w).eval (G.regularL s⁻¹ b) := hqe z
            _ = (s * F.T.flow (d.coroot a) z w).eval b := by
              rw [← G.regular_apply, G.regular_left, inv_inv, G.regular_apply]
            _ = (F.T.flow (d.coroot a) z (s * w)).eval b := by
              rw [map_mul, F.T.flow_fixed (d.coroot a) z hsT]
            _ = (↑((z ^ Lattice.pair i (d.coroot a))⁻¹) : K) * (s * w).eval b := by
              have hfw := F.T.flow_weight hb (d.coroot a) z (s * w)
              rwa [hε0, sub_zero, sub_zero] at hfw
        by_cases hm1 : Lattice.pair i (d.coroot a) = -1
        · have hq_lin : q = Polynomial.X * C ((s * w).eval b) := by
            apply sub_eq_zero.mp
            apply poly_units_ext
            intro z
            rw [eval_sub, hflow_q, hm1, zpow_neg_one, inv_inv, eval_mul, eval_X, eval_C,
              sub_self, eval_zero]
          have h1 := congrArg (fun r : K[X] => r.coeff 1) hq_lin
          rw [hq1, Polynomial.coeff_X_mul, Polynomial.coeff_C_zero] at h1
          exact h1.symm
        · have hge0 : 0 ≤ Lattice.pair i (d.coroot a) := by omega
          have hq_const : q.eval 0 = 0 := by
            have h1 : s.eval b = 0 := by
              obtain ⟨t', ht'⟩ := Lattice.separate (K := K) hi0
              obtain ⟨s₀, rfl⟩ := hsT
              have he := F.T.test_eig_iff.mp hb t'
              have h2 := congrArg (fun r : A => (F.T.τ s₀).eval r) he
              rw [G.diagonal_apply, map_smul, smul_eq_mul] at h2
              change ((conjugate (F.T.τ t')).point (F.T.τ s₀)).eval b = _ at h2
              rw [conjugate_at, ← map_inv, ← map_mul, ← map_mul, mul_comm t'⁻¹,
                mul_assoc, inv_mul_cancel, mul_one] at h2
              by_contra hnz
              rw [character_zero] at ht'
              exact ht' (Units.ext (mul_right_cancel₀ hnz ((one_mul _).trans h2).symm))
            rw [hq0, ← G.regular_one, G.regular_left, inv_inv, mul_one, G.regular_apply, h1]
          exact poly_nonpositive q ((s * w).eval b) hge0 hq_const fun z => by
            rw [hflow_q, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
              zpow_zero, Units.val_one, one_mul]
      apply hv0
      apply Subtype.ext
      apply Dual.ext
      intro b
      let sp := F.T.diagonal_split
      rw [← sp.sum_proj b, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hneg : i = -β
      · subst hneg
        apply hkill (-β) (sp.proj (-β) b) (sp.weight_proj (-β) b)
        · rw [neg_pair]; omega
        · exact neg_ne_zero.mpr ((d.positive β).mp hβ).1
      · obtain ⟨t', ht'⟩ := Lattice.separate (K := K) (sub_ne_zero.mpr (Ne.symm hneg))
        have h1 := congrArg (fun w : G.lie => w.val.lin (sp.proj i b)) (hw t')
        have h2 : (localAd (F.T.τ t') v).val.lin (sp.proj i b) =
            (character (-i) t' : K) * v.val.lin (sp.proj i b) := by
          change v.val.lin ((conjugate (F.T.τ t')⁻¹).pull (sp.proj i b)) = _
          have h3 := F.T.test_eig_iff.mp (sp.weight_proj i b) t'⁻¹
          rw [G.diagonal_apply, map_inv, character_inv] at h3
          rw [h3, map_smul, smul_eq_mul, character_neg]
        rw [h2] at h1
        change _ = (character β t' : K) * v.val.lin (sp.proj i b) at h1
        by_contra hnz
        have heq_ch : character (-i) t' = character β t' := Units.ext (mul_right_cancel₀ hnz h1)
        apply ht'
        rw [sub_eq_add_neg, character_add, character_neg, ← heq_ch, character_neg,
          inv_inv, mul_inv_cancel, character_zero]
    subst hβ_eq
    exact ⟨x, rfl⟩
  obtain ⟨s, rfl⟩ := hu₁_Ua
  rw [hc1, one_smul, map_add, hY'_stat.2 s] at heq_step
  have hmc : (1 : K) • localAd ((p.root a g.root).plus.u s) f + Y' =
      (1 : K) • localAd ((p.root a g.root).plus.u 0) f + X' := by
    rw [(p.root a g.root).plus.zero, localAd_one, one_smul, one_smul]
    exact heq_step
  obtain ⟨hs0, hY'eq⟩ := g.middle_cancel (p.root a g.root) hf_wt hf_ne hY'_stat.1 hX'_stat.1
    one_ne_zero hmc
  subst hs0
  exact ⟨hc1, (p.root a g.root).plus.zero, hY'eq⟩

/-- Recursive recovery of `(u, t)` in `B ∩ C_G(X)` along the perpendicular cascade. -/
private theorem stabilizer_X_induction (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {p : d.RootGroups} (hs : p.RootSpaces)
    {S C C_done : Finset F.P}
    (hc : Cascade d.coroot S C)
    (hS : d.Subsystem S)
    (hS_eq : S = d.roots.filter (fun β => ∀ b ∈ C_done, Lattice.pair β (d.coroot b) = 0))
    {u : G.Point K} (hu : u ∈ uCentral F d C_done)
    {t : TorusPoints K F.rank}
    (hfix : localAd (u * F.T.τ t) (∑ b ∈ C, p.vectors b) = ∑ b ∈ C, p.vectors b) :
    u = 1 ∧ ∀ b ∈ C, character b t = 1 := by
  induction hc generalizing C_done u with
  | empty =>
    refine ⟨?_, fun _ hb => (Finset.notMem_empty _ hb).elim⟩
    have hbot : uCentral F d C_done ≤ ⊥ := by
      refine rising_subgroup_le_of_roots red F d hs
        (fun _ hx => hx.1) (uCentral_normal F d C_done)
        (fun _ _ _ hx => by rw [Subgroup.mem_bot.mp hx, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _)
        bot_le ?_
      intro a ha ⟨v, hv, hv0, hw⟩
      exfalso
      have hmem : a ∈ (∅ : Finset F.P) := by
        rw [hS_eq]
        exact Finset.mem_filter.mpr ⟨ha, uCentral_lie_perp F d C_done hv hv0 hw⟩
      exact Finset.notMem_empty _ hmem
    exact Subgroup.mem_bot.mp (hbot hu)
  | @step S C a ha rest ih =>
    let g : d.Grade S a := ⟨hS, ha⟩
    have ha_not : a ∉ C := by
      intro hmem
      have h0 := (Finset.mem_filter.mp (rest.subset hmem)).2
      rw [g.two] at h0
      contradiction
    have hperp_eq : d.perp S a =
        d.roots.filter (fun β => ∀ b ∈ insert a C_done, Lattice.pair β (d.coroot b) = 0) := by
      ext β
      simp only [Flag.Data.perp, Finset.mem_filter, hS_eq, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hβ, hprev⟩, hpa⟩
        refine ⟨hβ, ?_⟩
        rintro b (rfl | hb)
        · exact hpa
        · exact hprev b hb
      · rintro ⟨hβ, hall⟩
        exact ⟨⟨hβ, fun b hb => hall b (Or.inr hb)⟩, hall a (Or.inl rfl)⟩
    obtain ⟨u₁, hu₁, u₀, hu₀, rfl, hu₀_f, hu₀_stat⟩ :=
      stabilizer_X_factor red F d hs g hS_eq hperp_eq hu
    let X' : G.lie := ∑ b ∈ C, p.vectors b
    have hX'_stat : Grade.Stationary (p.root a g.root) X' := by
      have h1 : X' = p.partialSum C (fun _ => 1) := by simp [X', RootGroups.partialSum]
      rw [h1]
      exact g.perp_sum p (p.root a g.root) rest.subset (fun _ => 1)
    have ht_stat : Grade.Stationary (p.root a g.root) (localAd (F.T.τ t) X') := by
      have h1 : localAd (F.T.τ t) X' = p.partialSum C (fun b => character (-b) t) := by
        simp only [X', map_sum, RootGroups.partialSum]
        refine Finset.sum_congr rfl fun b hb => ?_
        exact p.vectors_weight (g.sys.sub (Finset.mem_filter.mp (rest.subset hb)).1) t
      rw [h1]
      exact g.perp_sum p (p.root a g.root) rest.subset _
    have hY'_stat : Grade.Stationary (p.root a g.root) (localAd (u₀ * F.T.τ t) X') := by
      rw [localAd_mul]
      exact hu₀_stat _ ht_stat
    have heq_step : localAd u₁ ((character (-a) t : K) • p.vectors a +
        localAd (u₀ * F.T.τ t) X') = p.vectors a + X' := by
      have hsum : ∑ b ∈ insert a C, p.vectors b = p.vectors a + X' := Finset.sum_insert ha_not
      rw [hsum] at hfix
      have hmul : u₁ * u₀ * F.T.τ t = u₁ * (u₀ * F.T.τ t) := mul_assoc u₁ u₀ (F.T.τ t)
      rw [hmul, localAd_mul, map_add] at hfix
      have hf_act : localAd (u₀ * F.T.τ t) (p.vectors a) = (character (-a) t : K) • p.vectors a := by
        rw [localAd_mul, p.vectors_weight g.root t, map_smul, hu₀_f]
      rwa [hf_act] at hfix
    obtain ⟨hc1, hu₁1, hY'eq⟩ :=
      stabilizer_X_step red F d hs g hS_eq hu₁ hY'_stat hX'_stat heq_step
    have hchat : character a t = 1 := by
      have hneg : character (-a) t = 1 := Units.ext hc1
      rw [character_neg, inv_eq_one] at hneg
      exact hneg
    obtain ⟨hu₀1, hC⟩ := ih (hS.perp a) hperp_eq hu₀ hY'eq
    refine ⟨by rw [hu₁1, hu₀1, mul_one], fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hchat
    · exact hC b hb'

/-- On `K`-points, `B ∩ C_G(X) = T₀ = Ann_T Γ` for every family of nonzero negative
cascade root vectors `E` (Lemma 2.2, second equality). -/
theorem borel_centralizer_X_iff (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) (g : G.Point K) :
    (g ∈ F.plus ∧ localAd g (∑ i, E i) = ∑ i, E i) ↔ g ∈ T₀ d := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  let strong := hs.support.strong p
  obtain ⟨t₀, ht₀⟩ := hE.translate hs strong
  have hX0 : localAd (F.T.τ t₀) p.orbitSum = ∑ i, E i := by
    rw [RootGroups.orbitSum, p.tangent_sum strong]
    exact ht₀
  let g' : G.Point K := (F.T.τ t₀)⁻¹ * g * F.T.τ t₀
  have hg'_B : g' ∈ F.plus ↔ g ∈ F.plus := by
    constructor
    · intro h
      have heq : g = F.T.τ t₀ * g' * (F.T.τ t₀)⁻¹ := by dsimp only [g']; group
      rw [heq]
      exact F.plus.mul_mem (F.plus.mul_mem (torus_le_plus F ⟨t₀, rfl⟩) h)
        (F.plus.inv_mem (torus_le_plus F ⟨t₀, rfl⟩))
    · intro h
      exact F.plus.mul_mem (F.plus.mul_mem (F.plus.inv_mem (torus_le_plus F ⟨t₀, rfl⟩)) h)
        (torus_le_plus F ⟨t₀, rfl⟩)
  have hg'_T0 : g' ∈ T₀ d ↔ g ∈ T₀ d := by
    constructor
    · rintro ⟨t, ht, hann⟩
      refine ⟨t, ?_, hann⟩
      have heq : g = F.T.τ t₀ * g' * (F.T.τ t₀)⁻¹ := by dsimp only [g']; group
      rw [heq, ht, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
    · rintro ⟨t, rfl, hann⟩
      refine ⟨t, ?_, hann⟩
      change (F.T.τ t₀)⁻¹ * F.T.τ t * F.T.τ t₀ = F.T.τ t
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm t₀⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hg'_fix : localAd g' p.orbitSum = p.orbitSum ↔ localAd g (∑ i, E i) = ∑ i, E i := by
    rw [← hX0]
    constructor
    · intro h
      have h1 := congrArg (localAd (F.T.τ t₀)) h
      have hm : F.T.τ t₀ * g' = g * F.T.τ t₀ := by dsimp only [g']; group
      rw [← localAd_mul, hm, localAd_mul] at h1
      exact h1
    · intro h
      have h1 := congrArg (localAd (F.T.τ t₀)⁻¹) h
      have hm1 : (F.T.τ t₀)⁻¹ * F.T.τ t₀ = 1 := inv_mul_cancel _
      have hm2 : (F.T.τ t₀)⁻¹ * (g * F.T.τ t₀) = g' := by dsimp only [g']; group
      rw [← localAd_mul, ← localAd_mul, ← localAd_mul, hm1, localAd_one,
        show (F.T.τ t₀)⁻¹ * g * F.T.τ t₀ = g' from rfl] at h1
      exact h1
  rw [← hg'_B, ← hg'_T0, ← hg'_fix]
  constructor
  · rintro ⟨hgB, hfix⟩
    rw [(d.halves red).1, F.T.half_mem] at hgB
    obtain ⟨_, ⟨t, rfl⟩, u, hu, hgu⟩ := hgB
    let u' : G.Point K := F.T.τ t * u * (F.T.τ t)⁻¹
    have hu'_mem : u' ∈ uCentral F d ∅ :=
      ⟨torus_normalizes_rising F d.twiceRho t hu, fun _ hb => (Finset.notMem_empty _ hb).elim⟩
    have hmul_eq : g' = u' * F.T.τ t := by
      rw [← hgu]; dsimp only [u']; group
    rw [hmul_eq] at hfix ⊢
    obtain ⟨hu'1, hcas⟩ := stabilizer_X_induction red F d hs d.recursion hs.support.subsystem
      (by ext β; simp) hu'_mem hfix
    rw [hu'1, one_mul]
    refine ⟨t, rfl, ?_⟩
    have hexp : d.Expansion := hs.lattice rank.central
    exact (hexp.annihilator (w0_involutive red F d) t).mpr hcas
  · rintro ⟨t, hgt, ht⟩
    rw [hgt]
    refine ⟨torus_le_plus F ⟨t, rfl⟩, ?_⟩
    rw [RootGroups.orbitSum, map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hexp : d.Expansion := hs.lattice rank.central
    have hbΓ : b ∈ d.Γ := hexp.root_gamma (w0_involutive red F d) b hb
    rw [p.vectors_weight (d.recursion.subset hb) t, character_neg, ht b hbΓ, inv_one,
      Units.val_one, one_smul]

/-- `F.plus ⊓ G.adjoint.stabilizer (atVector X) = T₀ d`. -/
theorem borel_inter_stabilizer_X (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    F.plus ⊓ G.adjoint.stabilizer (G.model.atVector (∑ i, E i)) = T₀ d := by
  apply Subgroup.ext
  intro g
  change g ∈ F.plus ∧ g ∈ G.adjoint.stabilizer (G.model.atVector (∑ i, E i)) ↔ _
  rw [← borel_centralizer_X_iff red F d hE g]
  apply and_congr_right
  intro _
  rw [AlgebraAction.mem_stabilizer]
  constructor
  · intro h
    have hinv : localAd g⁻¹ (∑ i, E i) = ∑ i, E i := by
      apply G.lieBasis.ext_elem
      intro j
      have hj := AlgHom.congr_fun h (MvPolynomial.X j)
      change G.model.atVector (∑ i, E i) (G.adjoint.act g (MvPolynomial.X j)) =
        G.model.atVector (∑ i, E i) (MvPolynomial.X j) at hj
      rw [atVector_adjoint_act, Restricted.atVector_X, Restricted.atVector_X] at hj
      exact hj
    have h1 := congrArg (localAd g) hinv
    rw [← localAd_mul, mul_inv_cancel, localAd_one] at h1
    exact h1.symm
  · intro h
    have hinv : localAd g⁻¹ (∑ i, E i) = ∑ i, E i := by
      have h1 := congrArg (localAd g⁻¹) h
      rw [← localAd_mul, inv_mul_cancel, localAd_one] at h1
      exact h1.symm
    apply MvPolynomial.algHom_ext
    intro j
    change G.model.atVector (∑ i, E i) (G.adjoint.act g (MvPolynomial.X j)) =
      G.model.atVector (∑ i, E i) (MvPolynomial.X j)
    rw [atVector_adjoint_act, hinv]

/-- Scheme-theoretic reduction: `(B ∩ C_G(X))_red = T₀` (equality of radical ideals in `A`). -/
theorem borel_inter_stabilizer_X_radical (red : G.Reductive) (F : G.Flag) (d : F.Data)
    {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    (Hull.ideal F.plus ⊔
      (G.adjoint.schemeStabilizer (G.model.atVector (∑ i, E i))).ideal).radical =
      Hull.ideal (T₀ d) := by
  let S := G.adjoint.schemeStabilizer (G.model.atVector (∑ i, E i))
  apply Ideal.ext
  intro a
  rw [← Vertex.vanishes_iff_radical K]
  constructor
  · intro h g hg
    have hgB : g ∈ F.plus := T₀_le_plus d hg
    have hgStab : g ∈ G.adjoint.stabilizer (G.model.atVector (∑ i, E i)) := by
      have hmem : g ∈ F.plus ⊓ G.adjoint.stabilizer (G.model.atVector (∑ i, E i)) := by
        rw [borel_inter_stabilizer_X red F d hE]
        exact hg
      exact hmem.2
    have hgS : S.ideal ≤ RingHom.ker g.eval.toRingHom := by
      rw [← S.test K g, AlgebraAction.schemeStabilizer_field]
      exact hgStab
    have hker : Hull.ideal F.plus ⊔ S.ideal ≤ RingHom.ker g.eval.toRingHom :=
      sup_le (fun x hx => hx g hgB) hgS
    exact h g.eval hker
  · intro h f hf
    have hgB : (⟨f⟩ : G.Point K) ∈ F.plus := by
      have hcl : G.Closed (F.plus : Set (G.Point K)) := F.positive.1.1
      by_contra hnot
      obtain ⟨φ, hφ_reg, hφ_nz, hφ_van⟩ := hcl ⟨f⟩ hnot
      obtain ⟨b, hb⟩ := hφ_reg.represent
      have hbI : b ∈ Hull.ideal F.plus := fun g hg => by rw [← hb]; exact hφ_van g hg
      exact hφ_nz (by rw [hb]; exact hf (Ideal.mem_sup_left hbI))
    have hgStab : (⟨f⟩ : G.Point K) ∈ G.adjoint.stabilizer (G.model.atVector (∑ i, E i)) := by
      rw [← AlgebraAction.schemeStabilizer_field]
      exact (S.test K ⟨f⟩).mpr (le_sup_right.trans hf)
    have hgT0 : (⟨f⟩ : G.Point K) ∈ T₀ d := by
      rw [← borel_inter_stabilizer_X red F d hE]
      exact ⟨hgB, hgStab⟩
    exact h ⟨f⟩ hgT0

end StabilizerX

/-! ### 3. The `SL₂` remark: `T^{w₀} = μ₂` vs `T₀ = 1` (`cascade.tex` L180–182) -/

section SL2Remark

/-- The `w₀`-fixed subfunctor `T^{w₀}(R)` of a maximal torus `T` over any `K`-algebra `R`,
defined via the torus coordinate chart `F.T.chartEquiv R`. -/
def T_w0_fixed {G : AffineGroup K A} (F : G.Flag) (d : F.Data)
    (R : Type) [CommRing R] [Algebra K R] :
    Subgroup ((Hull.scheme F.T.τ.range).Point R) where
  carrier := {t | ∀ a : F.P,
    ∏ i : Fin F.rank, (F.T.chartEquiv R t i) ^ (d.w₀ a i) =
    ∏ i : Fin F.rank, (F.T.chartEquiv R t i) ^ (a i)}
  one_mem' a := by simp
  mul_mem' {t₁ t₂} h₁ h₂ a := by
    simp only [map_mul, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, h₁ a, h₂ a]
  inv_mem' {t} ht a := by
    simp only [map_inv, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib, ht a]

/-- The group scheme `μ₂(R) = { u : Rˣ // u ^ 2 = 1 }`. -/
def mu2 (R : Type) [CommRing R] : Subgroup Rˣ where
  carrier := {u | u ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {u v} hu hv := by
    change (u * v) ^ 2 = 1
    rw [mul_pow, hu, hv, mul_one]
  inv_mem' {u} hu := by
    change u⁻¹ ^ 2 = 1
    rw [inv_pow, hu, inv_one]

/-- Remark after Lemma 2.2 (`cascade.tex` L180–182): for `SL₂`, `T₀ = 1` whereas
`T^{w₀} ≃ μ₂`; the fundamental character `ω` is trivial on `T₀` while restricting to
a nontrivial character of order two on `T^{w₀}(Trunc K 2)`. -/
theorem sl2_T0_vs_Tw0 (F : (SL2.group K).Flag) (d : F.Data) :
    T₀ d = ⊥ ∧
    (∀ (R : Type) [CommRing R] [Algebra K R],
      Nonempty (T_w0_fixed F d R ≃* mu2 R)) ∧
    (∀ t : TorusPoints K F.rank, F.T.τ t ∈ T₀ d → character (SL2.ω d) t = 1) ∧
    (∃ t : T_w0_fixed F d (Symbol.Jets.Trunc K 2),
      let val : (Symbol.Jets.Trunc K 2)ˣ :=
        ∏ i : Fin F.rank, (F.T.chartEquiv (Symbol.Jets.Trunc K 2) t.val i) ^ (SL2.ω d i)
      val ≠ 1 ∧ val ^ 2 = 1) := by
  have hT0 : T₀ d = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨t, rfl, ht⟩
    change F.T.τ t = 1
    have ht1 : t = 1 := by
      apply Lattice.character_separates_points
      intro a
      rw [character_one]
      exact ht a (by rw [SL2.self_dual d]; trivial)
    rw [ht1, map_one]
  have hrank : F.rank = 1 := (SL2.rank d).1
  let i0 : Fin F.rank := ⟨0, by omega⟩
  have huniq_fin (i : Fin F.rank) : i = i0 := Fin.ext (by omega)
  have hTw0_mem (R : Type) [CommRing R] [Algebra K R]
      (t : (Hull.scheme F.T.τ.range).Point R) :
      t ∈ T_w0_fixed F d R ↔ (F.T.chartEquiv R t i0) ^ 2 = 1 := by
    have hprod (a : F.P) :
        ∏ i : Fin F.rank, (F.T.chartEquiv R t i) ^ (a i) =
          (F.T.chartEquiv R t i0) ^ (a i0) := by
      rw [Finset.prod_eq_single_of_mem i0 (Finset.mem_univ _)]
      intro j _ hji; exact (hji (huniq_fin j)).elim
    constructor
    · intro h
      have h1 := h (Pi.single i0 1)
      rw [SL2.longest d, hprod, hprod] at h1
      simp only [Pi.neg_apply, Pi.single_eq_same, zpow_neg, zpow_one] at h1
      rw [sq, ← inv_eq_iff_mul_eq_one]
      exact h1
    · intro hsq a
      rw [SL2.longest d, hprod, hprod, Pi.neg_apply, zpow_neg]
      have hinv : (F.T.chartEquiv R t i0)⁻¹ = F.T.chartEquiv R t i0 :=
        inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq)
      rw [← inv_zpow, hinv]
  have hequiv (R : Type) [CommRing R] [Algebra K R] :
      Nonempty (T_w0_fixed F d R ≃* mu2 R) := by
    refine ⟨{
      toFun := fun t => ⟨F.T.chartEquiv R t.val i0, (hTw0_mem R t.val).mp t.property⟩
      invFun := fun u => ⟨(F.T.chartEquiv R).symm (fun _ => u.val),
        (hTw0_mem R _).mpr (by rw [MulEquiv.apply_symm_apply]; exact u.property)⟩
      left_inv := fun t => by
        apply Subtype.ext
        apply (F.T.chartEquiv R).injective
        rw [MulEquiv.apply_symm_apply]
        funext i
        rw [huniq_fin i]
      right_inv := fun u => by
        apply Subtype.ext
        change F.T.chartEquiv R ((F.T.chartEquiv R).symm (fun _ => u.val)) i0 = u.val
        rw [MulEquiv.apply_symm_apply]
      map_mul' := fun t₁ t₂ => by
        apply Subtype.ext
        change F.T.chartEquiv R (t₁.val * t₂.val) i0 =
          F.T.chartEquiv R t₁.val i0 * F.T.chartEquiv R t₂.val i0
        rw [map_mul, Pi.mul_apply] }⟩
  refine ⟨hT0, hequiv, ?_, ?_⟩
  · intro t ht
    rw [hT0, Subgroup.mem_bot] at ht
    have ht1 : t = 1 := F.T.injective (ht.trans (map_one F.T.τ).symm)
    rw [ht1, character_one]
  · let R := Symbol.Jets.Trunc K 2
    let ε : R := DualTest.epsilon K
    have hε2 : ε * ε = 0 := DualTest.epsilon_square K
    have hu_sq : (1 + ε) * (1 + ε) = 1 := by
      calc
        (1 + ε) * (1 + ε) = 1 + (ε + ε) + ε * ε := by ring
        _ = 1 + 0 + 0 := by rw [twice K, hε2]
        _ = 1 := by ring
    let u : Rˣ := ⟨1 + ε, 1 + ε, hu_sq, hu_sq⟩
    have hu_sq' : u ^ 2 = 1 := Units.ext (by simpa [sq] using hu_sq)
    have hu_mu2 : u ∈ mu2 R := hu_sq'
    let t : T_w0_fixed F d R :=
      ⟨(F.T.chartEquiv R).symm (fun _ => u),
        (hTw0_mem R _).mpr (by rw [MulEquiv.apply_symm_apply]; exact hu_sq')⟩
    have ht_i0 : F.T.chartEquiv R t.val i0 = u := by
      change F.T.chartEquiv R ((F.T.chartEquiv R).symm (fun _ => u)) i0 = u
      rw [MulEquiv.apply_symm_apply]
    have hω_unit : SL2.ω d i0 = 1 ∨ SL2.ω d i0 = -1 := by
      have hcoord := SL2.coordinates_weight d (Pi.single i0 1)
      have h0 := congrArg (fun f : F.P => f i0) hcoord
      simp only [Pi.smul_apply, zsmul_eq_mul, Pi.single_eq_same] at h0
      exact (Int.eq_one_or_neg_one_of_mul_eq_one' h0).imp And.right And.right
    have hval_eq : (∏ i : Fin F.rank, (F.T.chartEquiv R t.val i) ^ (SL2.ω d i)) = u := by
      rw [Finset.prod_eq_single_of_mem i0 (Finset.mem_univ _)]
      · rw [ht_i0]
        rcases hω_unit with h1 | h1
        · rw [h1, zpow_one]
        · rw [h1, zpow_neg_one]
          exact inv_eq_of_mul_eq_one_right (by simpa [sq] using hu_sq')
      · intro j _ hji; exact (hji (huniq_fin j)).elim
    refine ⟨t, ?_, ?_⟩
    · rw [hval_eq]
      intro hu1
      have hε0 : ε = 0 := by
        have h1 : (1 : R) + ε = 1 := congrArg Units.val hu1
        exact add_left_cancel (h1.trans (add_zero 1).symm)
      have hslope : DualTest.slope K K ε = 1 := by
        change DualTest.slope K K (Symbol.Jets.cut K 2 Polynomial.X) = 1
        rw [DualTest.slope_cut, Polynomial.coeff_X_one]
      rw [hε0, map_zero] at hslope
      exact zero_ne_one hslope
    · rw [hval_eq]
      exact hu_sq'

end SL2Remark

end
end CharTwo.Highest
