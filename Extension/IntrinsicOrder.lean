import CharTwo.DirectA
import CharTwo.HighestTangentCone
import CharTwo.BaseInvariants
import CharTwo.ScalarDescent
import CharTwo.FamilyImages
import CharTwo.FamilyFlat
import CharTwo.SymbolPGLInitial
import CharTwo.TateSeparation

/-!
# Order at the identity on `k[I]`, intrinsic extended Rees algebra, and the `PGL₂` contrast

This module establishes the first new strengthening of Theorem A (`thm:main`, `cor:intrinsic`
Part 1, `cor:field`), the intrinsic extended Rees identification (`eq:intrinsic-rees`), and the
`PGL₂` order-vs-augmentation contrast (`ex:sl2`) over **every** field `K` of characteristic two
(with no algebraic closure or perfection hypothesis):

1. `mem_F_iff_evalT_mem_involutionMaximal_pow` and `mem_orderAt_iff_tate_mem_pow`:
   For every characteristic-two field `K`, every finite-type connected reductive `G : AffineGroup K A`,
   every `e : Direct.Maps G red.smooth`, and every `q : ℕ` (including `q = 0`),
   `x ∈ G.F q ↔ (e.tate x).val ∈ (Highest.involutionMaximal G) ^ q`
   (and for every `j : ℤ`, `x ∈ G.orderAt j ↔ (e.tate x).val ∈ (Highest.involutionMaximal G) ^ j.toNat`).
2. `tateReesEquivIntrinsicFirst` (`eq:intrinsic-rees`):
   Over every characteristic-two field `K`, the extended Rees algebra `G.tateRees` identifies as a
   `Polynomial K`-algebra with the coefficientwise `G₁`-invariants (equivalently `g`-invariants)
   of the ordinary extended Rees algebra `Rees K (adic (involutionMaximal G))` of `k[I]` at `1`.
3. `pgl2_quad_order_not_mem_aug_sq` (`ex:sl2`):
   Over every characteristic-two field `K`, the Tate classes `b², bc, c²` in `T_{PGL₂}` have
   exact intrinsic order `2` yet lie outside the square of the augmentation ideal of `T_{PGL₂}`.
-/

namespace CharTwo.Extension.IntrinsicOrder
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Highest CharTwo.Family Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 900000

section GeneralField

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

omit [Algebra.FiniteType K A] in
/-- Forward inclusion: any Tate class of representative order at least `q` maps into the `q`-th
power of the identity maximal ideal `involutionMaximal G` in `k[I]`. -/
theorem evalT_mem_involutionMaximal_pow_of_mem_F {q : ℕ} {x : G.T} (hx : x ∈ G.F q) :
    G.evalT x ∈ (involutionMaximal G) ^ q := by
  obtain ⟨a, ha, rfl⟩ := mem_F.mp hx
  rw [show G.evalT (Symbol.cls G.σ.toRingHom a) = Inversion.restrict G.σ a.val from rfl,
    involutionMaximal, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Base change of `involutionMaximal G` along any field extension `L / K`. -/
theorem involutionMaximal_map_scalarI (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L] :
    (involutionMaximal G).map (G.scalarI L) = involutionMaximal (G.extendField L) := by
  rw [involutionMaximal, involutionMaximal, Ideal.map_map]
  have hcomp : (G.scalarI L).comp (Inversion.restrict G.σ).toRingHom =
      (Inversion.restrict (G.extendField L).σ).toRingHom.comp (Scalar.incl K L A) := by
    ext a
    exact G.scalarI_restrict L a
  rw [hcomp, ← Ideal.map_map, G.extendField_m L]

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Base change of powers of `involutionMaximal G` along any field extension `L / K`. -/
theorem involutionMaximal_pow_map_scalarI (G : AffineGroup K A) (L : Type) [Field L] [Algebra K L]
    (q : ℕ) :
    ((involutionMaximal G) ^ q).map (G.scalarI L) = (involutionMaximal (G.extendField L)) ^ q := by
  rw [Ideal.map_pow, involutionMaximal_map_scalarI]

end GeneralField

section AlgClosed

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- Step lemma over an algebraically closed field: if `x ∈ G.F k` and `G.evalT x` lies in
`(involutionMaximal G) ^ (k + 1)`, then `x ∈ G.F (k + 1)`. -/
theorem mem_F_succ_of_evalT_mem_involutionMaximal_pow (red : G.Reductive) {k : ℕ} {x : G.T}
    (hx : x ∈ G.F k) (he : G.evalT x ∈ (involutionMaximal G) ^ (k + 1)) :
    x ∈ G.F (k + 1) := by
  obtain ⟨a, ha, rfl⟩ := mem_F.mp hx
  change Inversion.restrict G.σ a.val ∈ (involutionMaximal G) ^ (k + 1) at he
  have htan : tangentConeMap G (G.initial red.smooth a.val ha) = 0 := by
    rw [tangentConeMap_initial G red.smooth ha]
    exact (term_eq_zero_iff (adic (involutionMaximal G)) _).mpr he
  have hinit_mem : G.initial red.smooth a.val ha ∈ involutionInitialIdeal G red.smooth := by
    rw [← ker_tangentConeMap G red.smooth, RingHom.mem_ker]
    exact htan
  have hcone_mem : G.initial red.smooth a.val ha ∈ G.polyD.equations.radical :=
    involutionInitialIdeal_le_cone_radical G red hinit_mem
  have hrestrict : G.polyD.restrict (G.initial red.smooth a.val ha) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hcone_mem
  let e : Direct.Maps G red.smooth := Direct.maps red
  have hcup_val : (e.cup (e.symbol (G.orderRepresentative a ha))).val = 0 := by
    have hinit := e.initial k a ha
    have hsym : e.symbol (G.orderRepresentative a ha) =
        G.extComparison.symm (G.polyD.cls (G.initialCycle red.smooth a ha)) := by
      rw [← hinit, AlgEquiv.symm_apply_apply]
    rw [hsym, e.cycle]
    exact hrestrict
  have hrep_zero : G.orderRepresentative a ha = 0 := by
    apply e.symbol.injective
    apply e.cup.injective
    rw [map_zero, map_zero]
    exact Subtype.ext hcup_val
  obtain ⟨b, hb⟩ := (G.orderRepresentative_zero_iff a ha).mp hrep_zero
  let z : fixedRing G.σ.toRingHom := ⟨a.val + (b + G.σ b), by
    change G.σ (a.val + (b + G.σ b)) = a.val + (b + G.σ b)
    rw [map_add, map_add, G.involutive b, show G.σ a.val = a.val from a.property,
      add_comm (G.σ b)]⟩
  have hcls : Symbol.cls G.σ.toRingHom z = Symbol.cls G.σ.toRingHom a :=
    (Symbol.cls_eq_iff z a).mpr ⟨b, (add_sub_cancel_left a.val (b + G.σ b)).symm⟩
  exact mem_F.mpr ⟨z, hb, hcls⟩

/-- Over an algebraically closed characteristic-two field, `x ∈ G.F q` holds if and only if
`G.evalT x ∈ (involutionMaximal G) ^ q`, for every `q : ℕ` (including `q = 0`). -/
theorem mem_F_iff_evalT_mem_involutionMaximal_pow_algClosed (red : G.Reductive)
    (q : ℕ) (x : G.T) :
    x ∈ G.F q ↔ G.evalT x ∈ (involutionMaximal G) ^ q := by
  constructor
  · exact evalT_mem_involutionMaximal_pow_of_mem_F
  · intro he
    induction q with
    | zero =>
      rw [Filtration.zero (W := G.F)]
      exact Submodule.mem_top
    | succ k ih =>
      have hk : x ∈ G.F k :=
        ih (Ideal.pow_le_pow_right (Nat.le_succ k) he)
      exact mem_F_succ_of_evalT_mem_involutionMaximal_pow red hk he

end AlgClosed

section ArbitraryField

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

/-- Intrinsic order at the identity over **every** field of characteristic two (`cor:intrinsic`
Part 1, `thm:main`, `cor:field`): `x ∈ G.F q ↔ G.evalT x ∈ (involutionMaximal G) ^ q`,
including `q = 0`. -/
theorem mem_F_iff_evalT_mem_involutionMaximal_pow (red : G.Reductive) (q : ℕ) (x : G.T) :
    x ∈ G.F q ↔ G.evalT x ∈ (involutionMaximal G) ^ q := by
  let L := AlgebraicClosure K
  let : CharP L 2 := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  have hT : Scalar.Extends K L (G.scalarT L) := G.scalarT_extends L
  have hI : Scalar.Extends K L (G.scalarI L) := red.involutions_extend L
  have hredL : (G.extendField L).Reductive := red.extendField L
  calc
    x ∈ G.F q
      ↔ G.scalarT L x ∈ (G.F q).map (G.scalarT L) := hT.map_mem_iff.symm
    _ ↔ G.scalarT L x ∈ (G.extendField L).F q := by rw [G.scalarT_F L q]
    _ ↔ (G.extendField L).evalT (G.scalarT L x) ∈
          (involutionMaximal (G.extendField L)) ^ q :=
        mem_F_iff_evalT_mem_involutionMaximal_pow_algClosed hredL q (G.scalarT L x)
    _ ↔ G.scalarI L (G.evalT x) ∈ ((involutionMaximal G) ^ q).map (G.scalarI L) := by
        rw [G.scalarI_eval L x, involutionMaximal_pow_map_scalarI G L q]
    _ ↔ G.evalT x ∈ (involutionMaximal G) ^ q := hI.map_mem_iff

/-- Formulated directly in terms of `e : Direct.Maps G red.smooth` and `G.F q` for all `q : ℕ`
(including `q = 0`). -/
theorem mem_F_iff_tate_mem_pow (red : G.Reductive) (e : Direct.Maps G red.smooth)
    (q : ℕ) (x : G.T) :
    x ∈ G.F q ↔ (e.tate x).val ∈ (involutionMaximal G) ^ q := by
  have he : (e.tate x).val = G.evalT x := by
    obtain ⟨a, rfl⟩ := cls_surjective G.σ.toRingHom x
    exact e.fixed a
  rw [he]
  exact mem_F_iff_evalT_mem_involutionMaximal_pow red q x

/-- Formulated in terms of the `ℤ`-indexed filtration `G.orderAt j` and `e : Direct.Maps G red.smooth`,
matching `Direct.AAt.representative` over every characteristic-two field. -/
theorem mem_orderAt_iff_tate_mem_pow (red : G.Reductive) (e : Direct.Maps G red.smooth)
    (j : ℤ) (x : G.T) :
    x ∈ G.orderAt j ↔ (e.tate x).val ∈ (involutionMaximal G) ^ j.toNat :=
  mem_F_iff_tate_mem_pow red e j.toNat x

/-- Nonnegative-integer specialization of `mem_orderAt_iff_tate_mem_pow`. -/
theorem mem_orderAt_nat_iff_tate_mem_pow (red : G.Reductive) (e : Direct.Maps G red.smooth)
    (q : ℕ) (x : G.T) :
    x ∈ G.orderAt (q : ℤ) ↔ (e.tate x).val ∈ (involutionMaximal G) ^ q := by
  rw [G.orderAt_nat]
  exact mem_F_iff_tate_mem_pow red e q x

/-! ### Equation `eq:intrinsic-rees`: intrinsic extended Rees algebra of `k[I]` -/

/-- The ordinary extended Rees algebra `∑_{q ∈ ℤ} n_I^q t^{-q} ⊆ k[I][t, t⁻¹]` of the reduced
involution locus `I` at `1`. -/
abbrev intrinsicRees (G : AffineGroup K A) :=
  Family.Rees K (adic (involutionMaximal G))

/-- The `Polynomial K`-subalgebra of `intrinsicRees G` whose coefficients all lie in
`k[I]^{G₁} = (G.involutionAction s).firstInvariants`. -/
def intrinsicReesFirstInvariants (G : AffineGroup K A) (s : G.Smooth) :
    Subalgebra (Polynomial K) (intrinsicRees G) where
  carrier := {y | ∀ i : ℤ, y.val.coeff i ∈ (G.involutionAction s).firstInvariants}
  mul_mem' {x y} hx hy i := by
    change (x.val * y.val).coeff i ∈ (G.involutionAction s).firstInvariants
    rw [AddMonoidAlgebra.coeff_mul]
    refine Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => ?_
    dsimp only
    split_ifs
    · exact Subalgebra.mul_mem _ (hx a) (hy b)
    · exact Subalgebra.zero_mem _
  add_mem' {x y} hx hy i := by
    change (x.val + y.val).coeff i ∈ (G.involutionAction s).firstInvariants
    rw [AddMonoidAlgebra.coeff_add]
    exact Subalgebra.add_mem _ (hx i) (hy i)
  algebraMap_mem' p i := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      change ((algebraMap (Polynomial K) (intrinsicRees G) p).val +
        (algebraMap (Polynomial K) (intrinsicRees G) q).val).coeff i ∈ _
      rw [AddMonoidAlgebra.coeff_add]
      exact Subalgebra.add_mem _ hp hq
    | monomial n c =>
      have hval : (algebraMap (Polynomial K) (intrinsicRees G) (Polynomial.monomial n c)).val =
          AddMonoidAlgebra.single (n : ℤ) (algebraMap K G.Involutions c) := by
        change (Polynomial.aeval (Increasing.parameter (J := Family.filtration K
          (adic (involutionMaximal G)))) (Polynomial.monomial n c)).val = _
        rw [Polynomial.aeval_monomial]
        have hpow : ∀ m : ℕ, ((Increasing.parameter (J := Family.filtration K
            (adic (involutionMaximal G)))) ^ m).val = AddMonoidAlgebra.single (m : ℤ) (1 : G.Involutions) := by
          intro m
          induction m with
          | zero =>
            simp only [pow_zero, Nat.cast_zero]
            rfl
          | succ m ihm =>
            rw [pow_succ, Subalgebra.coe_mul, ihm, Increasing.parameter_val,
              AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_succ]
        rw [Subalgebra.coe_mul, hpow n]
        have hsc : (algebraMap K (intrinsicRees G) c).val =
            AddMonoidAlgebra.single (0 : ℤ) (algebraMap K G.Involutions c) := by
          rw [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul]
          change c • AddMonoidAlgebra.single (0 : ℤ) (1 : G.Involutions) = _
          rw [AddMonoidAlgebra.smul_single, Algebra.smul_def, mul_one]
        rw [hsc, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [hval, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Subalgebra.algebraMap_mem _ c
      · exact Subalgebra.zero_mem _

/-- The `Polynomial K`-subalgebra of `intrinsicRees G` whose coefficients all lie in
`k[I]^g = (G.involutionAction s).lieInvariants`. -/
def intrinsicReesLieInvariants (G : AffineGroup K A) (s : G.Smooth) :
    Subalgebra (Polynomial K) (intrinsicRees G) :=
  (intrinsicReesFirstInvariants G s).copy
    {y | ∀ i : ℤ, y.val.coeff i ∈ (G.involutionAction s).lieInvariants}
    (by
      ext y
      change (∀ i : ℤ, y.val.coeff i ∈ (G.involutionAction s).lieInvariants) ↔
        (∀ i : ℤ, y.val.coeff i ∈ (G.involutionAction s).firstInvariants)
      rw [G.involution_invariants s])

theorem intrinsicReesFirst_eq_lie (G : AffineGroup K A) (s : G.Smooth) :
    intrinsicReesFirstInvariants G s = intrinsicReesLieInvariants G s := by
  ext y
  change (∀ i : ℤ, y.val.coeff i ∈ (G.involutionAction s).firstInvariants) ↔
    (∀ i : ℤ, y.val.coeff i ∈ (G.involutionAction s).lieInvariants)
  rw [G.involution_invariants s]

omit [Algebra.FiniteType K A] in
/-- `G.evalT` preserves the extended Rees filtration from `G.F` to `adic (involutionMaximal G)`. -/
theorem evalT_preserves_rees (G : AffineGroup K A) :
    (Family.filtration K G.F).Preserves
      (Family.filtration K (adic (involutionMaximal G))) G.evalT := by
  intro m x hx
  exact evalT_mem_involutionMaximal_pow_of_mem_F hx

/-- The canonical `Polynomial K`-algebra homomorphism from `G.tateRees` into `intrinsicRees G`
induced coefficientwise by `G.evalT`. -/
def tateReesToIntrinsic (G : AffineGroup K A) :
    G.tateRees →ₐ[Polynomial K] intrinsicRees G :=
  (evalT_preserves_rees G).paramMap

omit [Algebra.FiniteType K A] in
theorem tateReesToIntrinsic_coeff (G : AffineGroup K A) (x : G.tateRees) (i : ℤ) :
    (tateReesToIntrinsic G x).val.coeff i = G.evalT (x.val.coeff i) :=
  (evalT_preserves_rees G).param_coeff x i

/-- `tateReesToIntrinsic G` is injective for every connected reductive group over every
characteristic-two field. -/
theorem tateReesToIntrinsic_injective (red : G.Reductive) :
    Function.Injective (tateReesToIntrinsic G) := by
  apply (evalT_preserves_rees G).param_injective
  have he : ∀ x, ((Direct.maps red).tate x).val = G.evalT x := fun x => by
    obtain ⟨a, rfl⟩ := cls_surjective G.σ.toRingHom x
    exact (Direct.maps red).fixed a
  intro x y hxy
  apply (Direct.maps red).tate.injective
  exact Subtype.ext ((he x).trans (hxy.trans (he y).symm))

/-- Equation `eq:intrinsic-rees`: the range of `tateReesToIntrinsic G` inside
`Rees K (adic (involutionMaximal G))` is precisely the coefficientwise `G₁`-invariants
(equivalently `g`-invariants) over every characteristic-two field `K`. -/
theorem tateReesToIntrinsic_range (red : G.Reductive) :
    (tateReesToIntrinsic G).range = intrinsicReesFirstInvariants G red.smooth := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ i
    change (tateReesToIntrinsic G x).val.coeff i ∈ (G.involutionAction red.smooth).firstInvariants
    rw [tateReesToIntrinsic_coeff]
    exact G.evalT_invariant red.smooth (x.val.coeff i)
  · intro hy
    change ∃ x, (evalT_preserves_rees G).paramMap x = y
    rw [(evalT_preserves_rees G).param_image]
    intro i
    let e := Direct.maps red
    let x := e.tate.symm ⟨y.val.coeff i, hy i⟩
    have hval : G.evalT x = y.val.coeff i := by
      have h1 : (e.tate x).val = y.val.coeff i := congrArg Subtype.val (e.tate.apply_symm_apply _)
      have h2 : (e.tate x).val = G.evalT x := by
        obtain ⟨a, ha⟩ := cls_surjective G.σ.toRingHom x
        rw [← ha]
        exact e.fixed a
      exact h2.symm.trans h1
    have hxmem : x ∈ G.F (-i).toNat := by
      rw [mem_F_iff_evalT_mem_involutionMaximal_pow red (-i).toNat x, hval]
      exact y.property i
    exact ⟨x, hxmem, hval⟩

/-- Canonical `Polynomial K`-algebra isomorphism `G.tateRees ≃ₐ[Polynomial K] intrinsicReesFirstInvariants`
(`eq:intrinsic-rees`) over every characteristic-two field `K`. -/
def tateReesEquivIntrinsicFirst (red : G.Reductive) :
    G.tateRees ≃ₐ[Polynomial K] intrinsicReesFirstInvariants G red.smooth :=
  (AlgEquiv.ofInjective (tateReesToIntrinsic G) (tateReesToIntrinsic_injective red)).trans
    (Subalgebra.equivOfEq _ _ (tateReesToIntrinsic_range red))

theorem tateReesEquivIntrinsicFirst_coeff (red : G.Reductive) (x : G.tateRees) (i : ℤ) :
    ((tateReesEquivIntrinsicFirst red x).val.val.coeff i) = G.evalT (x.val.coeff i) :=
  tateReesToIntrinsic_coeff G x i

/-- Equivalent formulation with coefficientwise `g`-invariants (`lieInvariants`). -/
def tateReesEquivIntrinsicLie (red : G.Reductive) :
    G.tateRees ≃ₐ[Polynomial K] intrinsicReesLieInvariants G red.smooth :=
  (tateReesEquivIntrinsicFirst red).trans
    (Subalgebra.equivOfEq _ _ (intrinsicReesFirst_eq_lie G red.smooth))

end ArbitraryField

section PGL2Contrast

attribute [local instance] PGL2.finite_type

/-- Example `ex:sl2` remark over every characteristic-two field `K`: in `T_{PGL₂}`, each quadratic
generator `b², bc, c²` (`PGL2.quadTate K i j`) has exact intrinsic order `2` (in `G.F 2 \ G.F 3`
and `(involutionMaximal)^2 \ (involutionMaximal)^3`), yet lies outside the square of the
augmentation ideal `RingHom.ker (PGL2.group K).tateCounit` of `T_{PGL₂}`. -/
theorem pgl2_quad_order_not_mem_aug_sq (K : Type) [Field K] [CharP K 2] (i j : Fin 2) :
    let G := PGL2.group K
    let red := PGL2.reductive K
    let z := PGL2.quadTate K i j
    z ∈ G.orderAt 2 ∧
    z ∉ G.orderAt 3 ∧
    ((Direct.maps red).tate z).val ∈ (involutionMaximal G) ^ 2 ∧
    ((Direct.maps red).tate z).val ∉ (involutionMaximal G) ^ 3 ∧
    z ∉ (RingHom.ker G.tateCounit) ^ 2 := by
  intro G red z
  have hord : z ∈ G.F 2 ∧ z ∉ G.F 3 := PGL2.quad_order K i j
  have h2 : z ∈ G.orderAt 2 := by
    change z ∈ G.F (2 : ℤ).toNat
    exact hord.1
  have h3 : z ∉ G.orderAt 3 := by
    change z ∉ G.F (3 : ℤ).toNat
    exact hord.2
  have hi2 : ((Direct.maps red).tate z).val ∈ (involutionMaximal G) ^ 2 :=
    (mem_F_iff_tate_mem_pow red (Direct.maps red) 2 z).mp hord.1
  have hi3 : ((Direct.maps red).tate z).val ∉ (involutionMaximal G) ^ 3 :=
    fun h => hord.2 ((mem_F_iff_tate_mem_pow red (Direct.maps red) 3 z).mpr h)
  have hnot_aug : z ∉ (RingHom.ker G.tateCounit) ^ 2 := by
    intro hmem
    have h1 : RingHom.ker G.tateCounit = G.F 1 := (AffineGroup.F_one G).symm
    have h12 : G.F 2 = G.F 1 := PGL2.no_odd_steps K (by decide : Odd 1)
    have hsq : (RingHom.ker G.tateCounit) ^ 2 ≤ G.F 3 := by
      rw [h1, ← h12, pow_two]
      exact (G.F_mul 2 2).trans (Filtration.down (W := G.F) (by decide : 3 ≤ 4))
    exact hord.2 (hsq hmem)
  exact ⟨h2, h3, hi2, hi3, hnot_aug⟩

end PGL2Contrast

end
end CharTwo.Extension.IntrinsicOrder

#print axioms CharTwo.Extension.IntrinsicOrder.mem_F_iff_evalT_mem_involutionMaximal_pow
#print axioms CharTwo.Extension.IntrinsicOrder.mem_orderAt_iff_tate_mem_pow
#print axioms CharTwo.Extension.IntrinsicOrder.tateReesEquivIntrinsicFirst
#print axioms CharTwo.Extension.IntrinsicOrder.tateReesEquivIntrinsicLie
#print axioms CharTwo.Extension.IntrinsicOrder.pgl2_quad_order_not_mem_aug_sq
