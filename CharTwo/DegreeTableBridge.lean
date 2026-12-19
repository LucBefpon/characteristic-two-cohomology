import CharTwo.DegreeTableCascade
import CharTwo.SymbolIndexChoices
import CharTwo.SymbolIndexRoots
import CharTwo.SymbolParityAdjoint
import CharTwo.SymbolParityAction
import CharTwo.ManuscriptB

/-!
# Bridge from `CartanSystem` to `AffineGroup.Flag.Data` and Theorem B

Whenever a connected reductive affine group `G` over an algebraically closed
field of characteristic 2 has simple roots matching a `CartanSystem n` `R`,
its actual positive roots, coroots, Kostant cascade, `η`, `2ρ^∨`, `w₀`,
degrees, heights, and invariants agree with those of `R`.

Under a simply connected weight basis (`SimplyConnected`), `d.Λ` is identified
with opposition-symmetric tuples in `ℕ^n`, and when a degree `q` has a unique
weight `i₀ ∈ d.Λ`, Theorem B yields a `G`-equivariant linear isomorphism
`Untwist.sub (G.FirstExtq q) ≃ₗ[K] d.nabla i₀.val`.
-/
namespace CharTwo.DegreeTable
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
noncomputable section
set_option autoImplicit false

section Bridge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}

/-- A flag's root data `d` realizes the Cartan system `R` if its simple roots
are bijectively indexed by `Fin n` with matching Cartan matrix `⟨α_i, α_j^∨⟩ = R.C i j`. -/
structure HasType (d : F.Data) {n : ℕ} (R : CartanSystem n) where
  simpleEquiv : Fin n ≃ Data.simpleRoots d.roots
  cartan : ∀ i j : Fin n,
    Lattice.pair (simpleEquiv i).val (d.coroot (simpleEquiv j).val) = R.C i j

namespace HasType
variable {d : F.Data} {n : ℕ} {R : CartanSystem n} (ht : HasType d R)

/-- The `i`-th simple root in `F.P`. -/
def simple (i : Fin n) : F.P := (ht.simpleEquiv i).val

/-- The `i`-th simple coroot in `F.Y`. -/
def simpleCoroot (i : Fin n) : F.Y := d.coroot (ht.simple i)

theorem simple_mem_simpleRoots (i : Fin n) : ht.simple i ∈ Data.simpleRoots d.roots :=
  (ht.simpleEquiv i).property

theorem simple_mem_roots (i : Fin n) : ht.simple i ∈ d.roots :=
  (Data.mem_simpleRoots.mp (ht.simple_mem_simpleRoots i)).1

/-- Linear map sending simple-root coordinates to `F.P`. -/
def rootMap : (Fin n → ℤ) →ₗ[ℤ] F.P where
  toFun x := ∑ i, x i • ht.simple i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Linear map sending simple-coroot coordinates to `F.Y`. -/
def corootMap : (Fin n → ℤ) →ₗ[ℤ] F.Y where
  toFun y := ∑ j, y j • ht.simpleCoroot j
  map_add' y₁ y₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem rootMap_unitVec (i : Fin n) : ht.rootMap (unitVec i) = ht.simple i := by
  change ∑ j, unitVec i j • ht.simple j = ht.simple i
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hj; simp [unitVec, hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem corootMap_unitVec (j : Fin n) : ht.corootMap (unitVec j) = ht.simpleCoroot j := by
  change ∑ k, unitVec j k • ht.simpleCoroot k = ht.simpleCoroot j
  rw [Finset.sum_eq_single j]
  · simp [unitVec]
  · intro k _ hk; simp [unitVec, hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem pair_rootMap_simpleCoroot (x : Fin n → ℤ) (j : Fin n) :
    Lattice.pair (ht.rootMap x) (ht.simpleCoroot j) = cartanPair R.C x (unitVec j) := by
  change Lattice.pair (∑ i, x i • ht.simple i) (ht.simpleCoroot j) = _
  rw [Lattice.sum_pair, cartanPair_unitVec_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lattice.smul_pair, simpleCoroot, simple, simple, ht.cartan i j]

theorem pair_simple_corootMap (i : Fin n) (y : Fin n → ℤ) :
    Lattice.pair (ht.simple i) (ht.corootMap y) = cartanPair R.C (unitVec i) y := by
  change Lattice.pair (ht.simple i) (∑ j, y j • ht.simpleCoroot j) = _
  rw [Lattice.pair_sum, cartanPair_unitVec_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsm : Lattice.pair (ht.simple i) (y j • ht.simpleCoroot j) =
      y j * Lattice.pair (ht.simple i) (ht.simpleCoroot j) := by
    simp only [Lattice.pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsm, simpleCoroot, simple, simple, ht.cartan i j, mul_comm]

theorem pair_rootMap_corootMap (x y : Fin n → ℤ) :
    Lattice.pair (ht.rootMap x) (ht.corootMap y) = cartanPair R.C x y := by
  change Lattice.pair (∑ i, x i • ht.simple i) (ht.corootMap y) = _
  rw [Lattice.sum_pair]
  unfold cartanPair
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lattice.smul_pair, ht.pair_simple_corootMap i y, cartanPair_unitVec_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem pair_any_corootMap (a : F.P) (y : Fin n → ℤ) :
    Lattice.pair a (ht.corootMap y) = ∑ j, Lattice.pair a (ht.simpleCoroot j) * y j := by
  change Lattice.pair a (∑ j, y j • ht.simpleCoroot j) = _
  rw [Lattice.pair_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Lattice.pair, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem rootMap_injective : Function.Injective ht.rootMap := by
  intro x₁ x₂ h
  apply sub_eq_zero.mp
  apply R.C_left_nondeg
  intro j
  rw [← ht.pair_rootMap_simpleCoroot, map_sub, h, sub_self, Lattice.zero_pair]

theorem corootMap_injective : Function.Injective ht.corootMap := by
  intro y₁ y₂ h
  apply sub_eq_zero.mp
  apply R.C_right_nondeg
  intro i
  rw [← ht.pair_simple_corootMap, map_sub, h, sub_self, Lattice.pair_zero]

theorem rootReflection_rootMap (i : Fin n) (x : Fin n → ℤ) :
    d.rootReflection (ht.simple i) (ht.rootMap x) = ht.rootMap (simpleRefl R.C i x) := by
  rw [Data.reflection_apply, simpleRefl, map_sub, map_smul, ht.rootMap_unitVec]
  change ht.rootMap x - Lattice.pair (ht.rootMap x) (ht.simpleCoroot i) • ht.simple i = _
  rw [ht.pair_rootMap_simpleCoroot]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem rootMap_mem_and_coroot {x : Fin n → ℤ} (hx : x ∈ R.posRoots) :
    ht.rootMap x ∈ d.roots ∧ d.coroot (ht.rootMap x) = ht.corootMap (R.coroot x) := by
  have hsupp := (d.index_geometry red).1
  have hnod := (d.parity red).reduced
  refine R.posRoots_induction
    (P := fun x => ht.rootMap x ∈ d.roots ∧ d.coroot (ht.rootMap x) = ht.corootMap (R.coroot x))
    ?_ ?_ x hx
  · intro i
    rw [ht.rootMap_unitVec, R.simple_coroot i, ht.corootMap_unitVec]
    exact ⟨ht.simple_mem_roots i, rfl⟩
  · intro i y hy hne ⟨hyR, hyC⟩
    have hne' : ht.simple i ≠ ht.rootMap y := fun he =>
      hne (ht.rootMap_injective (by rw [ht.rootMap_unitVec]; exact he.symm))
    have hmem : ht.rootMap (simpleRefl R.C i y) ∈ d.roots := by
      rw [← ht.rootReflection_rootMap i y]
      exact hsupp.simple_reflects hnod (ht.simple_mem_simpleRoots i) hyR hne'
    refine ⟨hmem, ?_⟩
    rw [R.coroot_simple_refl i y hy hne]
    funext k
    have hpair : ∀ z : F.P,
        Lattice.pair z (d.coroot (ht.rootMap (simpleRefl R.C i y))) =
          Lattice.pair z (ht.corootMap (simpleCorootRefl R.C i (R.coroot y))) := by
      intro z
      have hsym := (d.reflectionSymmetry (ht.simple i) (ht.simple_mem_roots i)).pair
        hyR hmem (ht.rootReflection_rootMap i y) (d.rootReflection (ht.simple i) z)
      have hinv : d.rootReflection (ht.simple i) (d.rootReflection (ht.simple i) z) = z :=
        DFunLike.congr_fun (d.reflection_involution (ht.simple i) (ht.simple_mem_roots i)) z
      change Lattice.pair (d.rootReflection (ht.simple i) (d.rootReflection (ht.simple i) z)) _ = _ at hsym
      rw [hinv] at hsym
      rw [hsym, hyC, Data.reflection_apply, Lattice.sub_pair, Lattice.smul_pair]
      change Lattice.pair z (ht.corootMap (R.coroot y)) -
          Lattice.pair z (ht.simpleCoroot i) * Lattice.pair (ht.simple i) (ht.corootMap (R.coroot y)) = _
      rw [ht.pair_simple_corootMap, simpleCorootRefl, map_sub, map_smul, ht.corootMap_unitVec]
      have hsub : Lattice.pair z (ht.corootMap (R.coroot y) -
          cartanPair R.C (unitVec i) (R.coroot y) • ht.simpleCoroot i) =
        Lattice.pair z (ht.corootMap (R.coroot y)) -
          cartanPair R.C (unitVec i) (R.coroot y) * Lattice.pair z (ht.simpleCoroot i) := by
        simp only [Lattice.pair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsub]
      ring
    have hk := hpair (Lattice.unitVector k)
    have hu : ∀ v : F.Y, Lattice.pair (Lattice.unitVector k) v = v k := fun v => by
      unfold Lattice.pair Lattice.unitVector
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hu, hu] at hk

/-- Every positive root of `d` is the image of a unique root in `R.posRoots`. -/
theorem mem_roots_iff (b : F.P) : b ∈ d.roots ↔ ∃ x ∈ R.posRoots, ht.rootMap x = b := by
  constructor
  · intro hb
    have hsupp := (d.index_geometry red).1
    have hnod := (d.parity red).reduced
    have hpos := hsupp.positive
    have aux : ∀ m : ℕ, ∀ c ∈ d.roots, (d.height c).toNat ≤ m →
        ∃ x ∈ R.posRoots, ht.rootMap x = c := by
      intro m
      induction m with
      | zero =>
        intro c hc hm
        have := hpos c hc
        omega
      | succ m ih =>
        intro c hc hm
        by_cases hs : c ∈ Data.simpleRoots d.roots
        · let i := ht.simpleEquiv.symm ⟨c, hs⟩
          refine ⟨unitVec i, R.simple_mem i, ?_⟩
          rw [ht.rootMap_unitVec, simple]
          exact congrArg Subtype.val (ht.simpleEquiv.apply_symm_apply ⟨c, hs⟩)
        · have hcl : c ∈ AddSubmonoid.closure (Data.simpleRoots d.roots : Set F.P) := by
            rw [← hpos.simple_closure (Finset.Subset.refl _)]
            exact AddSubmonoid.subset_closure hc
          have hcm : ∃ a ∈ Data.simpleRoots d.roots, 0 < d.metric a c := by
            by_contra! hle
            have hmet : ∀ z ∈ AddSubmonoid.closure (Data.simpleRoots d.roots : Set F.P),
                d.metric z c ≤ 0 := by
              intro z hz
              induction hz using AddSubmonoid.closure_induction with
              | mem u hu => exact hle u hu
              | zero => simp [Data.metric]
              | add u v _ _ hu hv => rw [d.index_metric_add]; exact add_nonpos hu hv
            have hcc := hmet c hcl
            have hcp := d.metric_pos ((d.positive c).mp hc).1
            omega
          obtain ⟨a, ha, hmac⟩ := hcm
          let i := ht.simpleEquiv.symm ⟨a, ha⟩
          have hai : ht.simple i = a := congrArg Subtype.val (ht.simpleEquiv.apply_symm_apply ⟨a, ha⟩)
          have hpair_pos : 0 < Lattice.pair c (ht.simpleCoroot i) := by
            have hmp := d.metric_pair (ht.simple_mem_roots i) c
            have hma := d.metric_pos ((d.positive _).mp (ht.simple_mem_roots i)).1
            rw [d.metric_symm c (ht.simple i)] at hmp
            rw [← hai] at hmac
            change Lattice.pair c (ht.simpleCoroot i) * d.metric (ht.simple i) (ht.simple i) =
              2 * d.metric (ht.simple i) c at hmp
            nlinarith
          have hne : ht.simple i ≠ c := fun he => hs (he ▸ ht.simple_mem_simpleRoots i)
          have hc' : d.rootReflection (ht.simple i) c ∈ d.roots :=
            hsupp.simple_reflects hnod (ht.simple_mem_simpleRoots i) hc hne
          have hht' : d.height (d.rootReflection (ht.simple i) c) < d.height c := by
            rw [Data.reflection_apply, Data.height, Lattice.sub_pair, Lattice.smul_pair]
            change d.height c - Lattice.pair c (ht.simpleCoroot i) * d.height (ht.simple i) < d.height c
            rw [d.simple_height red (ht.simple_mem_simpleRoots i)]
            omega
          have hpos' := hpos _ hc'
          obtain ⟨y, hy, hyc'⟩ := ih _ hc' (by omega)
          have hy_ne : y ≠ unitVec i := by
            intro he
            rw [he, ht.rootMap_unitVec] at hyc'
            have hback := congrArg (d.rootReflection (ht.simple i)) hyc'
            have hinv : d.rootReflection (ht.simple i) (d.rootReflection (ht.simple i) c) = c :=
              DFunLike.congr_fun (d.reflection_involution (ht.simple i) (ht.simple_mem_roots i)) c
            rw [d.reflection_neg (ht.simple i) (ht.simple_mem_roots i)] at hback
            have hhc : d.height c = -d.height (ht.simple i) := by
              rw [← hinv, ← hback, Data.height, Lattice.neg_pair]; rfl
            have hhs := d.simple_height red (ht.simple_mem_simpleRoots i)
            have := hpos c hc
            omega
          refine ⟨simpleRefl R.C i y, R.simple_refl_closed i y hy hy_ne, ?_⟩
          rw [← ht.rootReflection_rootMap i y, hyc']
          exact DFunLike.congr_fun (d.reflection_involution (ht.simple i) (ht.simple_mem_roots i)) c
    exact aux (d.height b).toNat b hb le_rfl
  · rintro ⟨x, hx, rfl⟩
    exact (ht.rootMap_mem_and_coroot red hx).1

theorem roots_eq : d.roots = R.posRoots.image ht.rootMap := by
  ext b
  rw [ht.mem_roots_iff red, Finset.mem_image]

theorem coroot_eq {x : Fin n → ℤ} (hx : x ∈ R.posRoots) :
    d.coroot (ht.rootMap x) = ht.corootMap (R.coroot x) :=
  (ht.rootMap_mem_and_coroot red hx).2

theorem pair_root_eq {x y : Fin n → ℤ} (hy : y ∈ R.posRoots) :
    Lattice.pair (ht.rootMap x) (d.coroot (ht.rootMap y)) = R.pair x y := by
  rw [ht.coroot_eq red hy, ht.pair_rootMap_corootMap]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] red in
private theorem highest_image {S : Finset (Fin n → ℤ)} {a : Fin n → ℤ}
    (h : Highest S a) : Lattice.Highest (S.image ht.rootMap) (ht.rootMap a) := by
  refine ⟨Finset.mem_image_of_mem _ h.1, fun b hb hba => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  congr 1
  apply h.2 y hy
  have hcl : AddSubmonoid.closure ((S.image ht.rootMap : Finset F.P) : Set F.P) =
      (AddSubmonoid.closure (S : Set (Fin n → ℤ))).map ht.rootMap.toAddMonoidHom := by
    rw [Finset.coe_image, AddMonoidHom.map_mclosure]
    rfl
  rw [hcl, ← map_sub] at hba
  obtain ⟨z, hz, hzeq⟩ := AddSubmonoid.mem_map.mp hba
  exact ht.rootMap_injective hzeq ▸ hz

private theorem cascade_image {S K : Finset (Fin n → ℤ)} (hS : S ⊆ R.posRoots)
    (hc : Cascade R.C R.coroot S K) :
    Lattice.Cascade d.coroot (S.image ht.rootMap) (K.image ht.rootMap) := by
  induction hc with
  | empty => simp [Lattice.Cascade.empty]
  | @step S K a high rest ih =>
    rw [Finset.image_insert]
    refine Lattice.Cascade.step (ht.highest_image high) ?_
    have hfilt : (S.image ht.rootMap).filter (fun b => Lattice.pair b (d.coroot (ht.rootMap a)) = 0) =
        (S.filter (fun b => cartanPair R.C b (R.coroot a) = 0)).image ht.rootMap := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hp⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rwa [ht.pair_root_eq red (hS high.1)] at hp
      · rintro ⟨x, ⟨hx, hp⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        rw [ht.pair_root_eq red (hS high.1)]
        exact hp
    rw [hfilt]
    exact ih ((Finset.filter_subset _ _).trans hS)

/-- The group's actual Kostant cascade matches `R.cascade`. -/
theorem cascade_eq : d.cascade = R.cascade.image ht.rootMap := by
  have hc : Lattice.Cascade d.coroot d.roots (R.cascade.image ht.rootMap) := by
    rw [ht.roots_eq red]
    exact ht.cascade_image red (Finset.Subset.refl _) R.cascade_valid
  have hsupp := (d.index_geometry red).1
  have hcomp := (hsupp.subsystem.cascade_iff hsupp.positive).mp hc
  exact ((d.kostant_iff red _).mp hcomp).symm

theorem η_eq : d.η = ht.corootMap R.η := by
  unfold Data.η CartanSystem.η
  rw [ht.cascade_eq red, Finset.sum_image (fun _ _ _ _ h => ht.rootMap_injective h), map_sum]
  exact Finset.sum_congr rfl fun b hb => ht.coroot_eq red (R.cascade_valid.subset hb)

theorem twiceRho_eq : d.twiceRho = ht.corootMap R.twiceRho := by
  unfold Data.twiceRho CartanSystem.twiceRho
  rw [ht.roots_eq red, Finset.sum_image (fun _ _ _ _ h => ht.rootMap_injective h), map_sum]
  exact Finset.sum_congr rfl fun b hb => ht.coroot_eq red hb

include ht in
theorem N_eq : d.N = R.N := by
  unfold Data.N CartanSystem.N
  rw [ht.roots_eq red, Finset.card_image_of_injective _ ht.rootMap_injective]

theorem degree_eq (a : F.P) :
    d.degree a = ∑ i, Lattice.pair a (ht.simpleCoroot i) * R.fundDegree i := by
  unfold Data.degree CartanSystem.fundDegree
  rw [ht.η_eq red, ht.pair_any_corootMap]

theorem height_eq (a : F.P) :
    d.height a = ∑ i, Lattice.pair a (ht.simpleCoroot i) * R.fundHeight i := by
  unfold Data.height CartanSystem.fundHeight
  rw [ht.twiceRho_eq red, ht.pair_any_corootMap]

theorem w₀_rootMap (x : Fin n → ℤ) : d.w₀ (ht.rootMap x) = ht.rootMap (R.w₀ x) := by
  have hexp := (d.index_geometry red).2 (ht.rootMap x)
  have hsum : ∑ b ∈ d.cascade, Lattice.pair (ht.rootMap x) (d.coroot b) • b =
      ht.rootMap (∑ b ∈ R.cascade, cartanPair R.C x (R.coroot b) • b) := by
    rw [ht.cascade_eq red, Finset.sum_image (fun _ _ _ _ h => ht.rootMap_injective h), map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_smul, ht.pair_root_eq red (R.cascade_valid.subset hb)]
    rfl
  rw [hsum] at hexp
  have hsub : d.w₀ (ht.rootMap x) = ht.rootMap x - ht.rootMap (∑ b ∈ R.cascade, cartanPair R.C x (R.coroot b) • b) := by
    rw [← hexp]; abel
  rw [hsub, ← map_sub]
  rfl

theorem w₀_simple (i : Fin n) : d.w₀ (ht.simple i) = -ht.simple (R.opp i) := by
  rw [← ht.rootMap_unitVec i, ht.w₀_rootMap red]
  change ht.rootMap (reflectSum R.C R.coroot R.cascade (unitVec i)) = _
  rw [R.w₀_simple i, map_neg, ht.rootMap_unitVec]

theorem pair_neg_w₀_simpleCoroot (a : F.P) (i : Fin n) :
    Lattice.pair (-d.w₀ a) (ht.simpleCoroot i) = Lattice.pair a (ht.simpleCoroot (R.opp i)) := by
  have hpar := d.parity red
  have hw := ht.w₀_simple red (R.opp i)
  rw [R.opp_involutive] at hw
  have hneg : -d.w₀ (ht.simple (R.opp i)) = ht.simple i := by rw [hw, neg_neg]
  have hsym := hpar.signed.cascade_coroot a (ht.simple_mem_roots (R.opp i))
  rw [d.expansion_iff.mp hpar.expansion] at hsym
  change Lattice.pair (-d.w₀ a) (d.coroot (-d.w₀ (ht.simple (R.opp i)))) =
    Lattice.pair a (ht.simpleCoroot (R.opp i)) at hsym
  rwa [hneg] at hsym

end HasType

/-- Simply connected character lattice: fundamental weights `ω_i` dual to the simple coroots
spanning the full character lattice `F.P`. -/
structure SimplyConnected {d : F.Data} {n : ℕ} {R : CartanSystem n} (ht : HasType d R) where
  omega : Fin n → F.P
  pair_omega : ∀ i j : Fin n, Lattice.pair (omega i) (ht.simpleCoroot j) = if i = j then 1 else 0
  span_omega : Submodule.span ℤ (Set.range omega) = ⊤

namespace SimplyConnected
variable {d : F.Data} {n : ℕ} {R : CartanSystem n} {ht : HasType d R} (sc : SimplyConnected ht)

/-- Fundamental-weight coordinate isomorphism `F.P ≃ₗ[ℤ] (Fin n → ℤ)`. -/
def weightEquiv : F.P ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun a i := Lattice.pair a (ht.simpleCoroot i)
  map_add' a b := funext fun i => Lattice.add_pair a b _
  map_smul' k a := funext fun i => Lattice.smul_pair k a _
  invFun c := ∑ i, c i • sc.omega i
  left_inv a := by
    have ha : a ∈ Submodule.span ℤ (Set.range sc.omega) := by rw [sc.span_omega]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      change ∑ j, Lattice.pair (sc.omega i) (ht.simpleCoroot j) • sc.omega j = sc.omega i
      rw [Finset.sum_eq_single i]
      · simp [sc.pair_omega]
      · intro j _ hj; simp [sc.pair_omega, Ne.symm hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | zero => simp [Lattice.zero_pair]
    | add x y _ _ hx hy =>
      dsimp only at hx hy ⊢
      simp only [Lattice.add_pair, add_smul, Finset.sum_add_distrib]
      rw [hx, hy]
    | smul k x _ hx =>
      dsimp only at hx ⊢
      simp only [Lattice.smul_pair, mul_smul, ← Finset.smul_sum]
      rw [hx]
  right_inv c := by
    funext j
    change Lattice.pair (∑ i, c i • sc.omega i) (ht.simpleCoroot j) = c j
    rw [Lattice.sum_pair, Finset.sum_eq_single j]
    · rw [Lattice.smul_pair, sc.pair_omega, ite_eq_left rfl, mul_one]
    · intro i _ hij; rw [Lattice.smul_pair, sc.pair_omega, ite_eq_right hij, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

theorem weightEquiv_apply (a : F.P) (i : Fin n) :
    sc.weightEquiv a i = Lattice.pair a (ht.simpleCoroot i) := rfl

theorem weightEquiv_symm_apply (c : Fin n → ℤ) :
    sc.weightEquiv.symm c = ∑ i, c i • sc.omega i := rfl

theorem weightEquiv_omega (i : Fin n) : sc.weightEquiv (sc.omega i) = unitVec i := by
  funext j
  rw [sc.weightEquiv_apply, sc.pair_omega, unitVec]
  by_cases h : i = j <;> simp [h, eq_comm]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
include red

theorem w₀_omega (i : Fin n) : d.w₀ (sc.omega i) = -sc.omega (R.opp i) := by
  apply neg_injective
  apply sc.weightEquiv.injective
  funext j
  rw [neg_neg, sc.weightEquiv_apply, ht.pair_neg_w₀_simpleCoroot red, sc.pair_omega,
    sc.weightEquiv_apply, sc.pair_omega]
  have hiff : i = R.opp j ↔ R.opp i = j := by
    constructor <;> intro h
    · rw [h, R.opp_involutive]
    · rw [← h, R.opp_involutive]
  simp [hiff]

theorem degree_omega (i : Fin n) : d.degree (sc.omega i) = R.fundDegree i := by
  rw [ht.degree_eq red, Finset.sum_eq_single i]
  · rw [sc.pair_omega, ite_eq_left rfl, one_mul]
  · intro j _ hij; rw [sc.pair_omega, ite_eq_right hij.symm, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem height_omega (i : Fin n) : d.height (sc.omega i) = R.fundHeight i := by
  rw [ht.height_eq red, Finset.sum_eq_single i]
  · rw [sc.pair_omega, ite_eq_left rfl, one_mul]
  · intro j _ hij; rw [sc.pair_omega, ite_eq_right hij.symm, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem degree_eq_weightDegree (a : F.P) : d.degree a = R.weightDegree (sc.weightEquiv a) :=
  ht.degree_eq red a

theorem height_eq_weightHeight (a : F.P) : d.height a = R.weightHeight (sc.weightEquiv a) :=
  ht.height_eq red a

theorem mem_Γ_iff (a : F.P) : a ∈ d.Γ ↔ R.SelfDual (sc.weightEquiv a) := by
  rw [d.mem_Γ]
  constructor
  · intro h i
    rw [sc.weightEquiv_apply, ← ht.pair_neg_w₀_simpleCoroot red, ← h]
    rfl
  · intro h
    apply sc.weightEquiv.injective
    funext i
    rw [sc.weightEquiv_apply, sc.weightEquiv_apply, ht.pair_neg_w₀_simpleCoroot red]
    exact (h i).symm

theorem dominant_iff (a : F.P) : d.Dominant a ↔ ∀ i, 0 ≤ sc.weightEquiv a i := by
  rw [d.dominant_iff_simple red]
  constructor
  · intro h i
    exact h _ (ht.simple_mem_simpleRoots i)
  · intro h b hb
    let i := ht.simpleEquiv.symm ⟨b, hb⟩
    have he : ht.simple i = b := congrArg Subtype.val (ht.simpleEquiv.apply_symm_apply ⟨b, hb⟩)
    rw [← he]
    exact h i

theorem mem_Λ_iff (a : F.P) :
    a ∈ d.Λ ↔ R.SelfDual (sc.weightEquiv a) ∧ ∀ i, 0 ≤ sc.weightEquiv a i := by
  change a ∈ d.Γ ∧ d.Dominant a ↔ _
  rw [sc.mem_Γ_iff red, sc.dominant_iff red]

/-- Additive submonoid of dominant self-dual fundamental-weight tuples in `ℕ^n`. -/
def DomSelfDualMonoid {n : ℕ} (R : CartanSystem n) : AddSubmonoid (Fin n → ℕ) where
  carrier := {c | R.DomSelfDual c}
  zero_mem' _ := rfl
  add_mem' {x y} hx hy i := by
    change x (R.opp i) + y (R.opp i) = x i + y i
    rw [hx i, hy i]

/-- Exact additive-monoid identification of `d.Λ` with opposition-symmetric nonnegative tuples. -/
def ΛEquiv : ↥d.Λ ≃+ ↥(DomSelfDualMonoid R) where
  toFun x := ⟨fun i => (sc.weightEquiv x.val i).toNat, fun i => by
    dsimp only
    have hsd := ((sc.mem_Λ_iff red x.val).mp x.property).1 i
    rw [hsd]⟩
  invFun c := ⟨sc.weightEquiv.symm (fun i => (c.val i : ℤ)), (sc.mem_Λ_iff red _).mpr (by
    rw [sc.weightEquiv.apply_symm_apply]
    exact ⟨fun i => by dsimp only; exact congrArg Int.ofNat (c.property i),
      fun i => Int.natCast_nonneg _⟩)⟩
  map_add' x y := Subtype.ext (funext fun i => by
    have hx := ((sc.mem_Λ_iff red x.val).mp x.property).2 i
    have hy := ((sc.mem_Λ_iff red y.val).mp y.property).2 i
    change (sc.weightEquiv (x.val + y.val) i).toNat =
      (sc.weightEquiv x.val i).toNat + (sc.weightEquiv y.val i).toNat
    rw [map_add, Pi.add_apply]
    omega)
  left_inv x := Subtype.ext (by
    apply sc.weightEquiv.injective
    rw [sc.weightEquiv.apply_symm_apply]
    funext i
    have hx := ((sc.mem_Λ_iff red x.val).mp x.property).2 i
    exact Int.toNat_of_nonneg hx)
  right_inv c := Subtype.ext (funext fun i => by
    change (sc.weightEquiv (sc.weightEquiv.symm (fun j => (c.val j : ℤ))) i).toNat = c.val i
    rw [sc.weightEquiv.apply_symm_apply, Int.toNat_natCast])

include sc in
theorem r_eq : d.r = R.orbitCount := by
  let e : ↥d.Γ ≃ₗ[ℤ] (↥R.repSet → ℤ) :=
    { toFun := fun x i => sc.weightEquiv x.val i.val
      map_add' := fun x y => funext fun i => by
        change sc.weightEquiv (x.val + y.val) i.val =
          sc.weightEquiv x.val i.val + sc.weightEquiv y.val i.val
        rw [map_add, Pi.add_apply]
      map_smul' := fun k x => funext fun i => by
        change sc.weightEquiv (k • x.val) i.val = k * sc.weightEquiv x.val i.val
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
      invFun := fun f =>
        ⟨sc.weightEquiv.symm (fun i =>
            if h : i ≤ R.opp i then f ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
            else f ⟨R.opp i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [R.opp_involutive]; exact le_of_not_ge h⟩⟩),
          (sc.mem_Γ_iff red _).mpr (by
            rw [sc.weightEquiv.apply_symm_apply]
            intro i
            dsimp only
            by_cases h : R.opp i ≤ i
            · by_cases heq : R.opp i = i
              · simp [heq]
              · have hlt : R.opp i < i := lt_of_le_of_ne h heq
                have h1 : R.opp i ≤ R.opp (R.opp i) := by rw [R.opp_involutive]; exact h
                have h2 : ¬(i ≤ R.opp i) := not_le.mpr hlt
                rw [dite_eq_left h1, dite_eq_right h2]
            · have hlt : i < R.opp i := lt_of_not_ge h
              have h1 : ¬(R.opp i ≤ R.opp (R.opp i)) := by rw [R.opp_involutive]; exact h
              have h2 : i ≤ R.opp i := hlt.le
              rw [dite_eq_right h1, dite_eq_left h2]
              congr 1; exact Subtype.ext (R.opp_involutive i))⟩
      left_inv := fun x => Subtype.ext (by
        apply sc.weightEquiv.injective
        rw [sc.weightEquiv.apply_symm_apply]
        funext i
        have hsd := (sc.mem_Γ_iff red x.val).mp x.property
        split_ifs with h
        · rfl
        · exact hsd i)
      right_inv := fun f => funext fun ⟨i, hi⟩ => by
        have hle : i ≤ R.opp i := (Finset.mem_filter.mp hi).2
        change (sc.weightEquiv (sc.weightEquiv.symm _) i) = f ⟨i, hi⟩
        rw [sc.weightEquiv.apply_symm_apply, dite_eq_left hle] }
  unfold Data.r CartanSystem.orbitCount
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

include sc in
theorem D_eq : d.D = R.D := by
  unfold Data.D CartanSystem.D
  rw [ht.N_eq red, sc.r_eq red]

include sc in
theorem ext_degree_support (q : ℕ) :
    G.FirstExtq q ≠ ⊥ ↔
      ∃ c : Fin n → ℕ, R.DomSelfDual c ∧ (∑ i, (c i : ℤ) * R.fundDegree i) = q := by
  rw [d.ext_degree_support red q]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(sc.ΛEquiv red x).val, (sc.ΛEquiv red x).property, ?_⟩
    rw [← hx, sc.degree_eq_weightDegree red x.val]
    unfold CartanSystem.weightDegree
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn := ((sc.mem_Λ_iff red x.val).mp x.property).2 i
    change ((sc.weightEquiv x.val i).toNat : ℤ) * _ = _
    rw [Int.toNat_of_nonneg hnn]
  · rintro ⟨c, hsd, hdeg⟩
    refine ⟨(sc.ΛEquiv red).symm ⟨c, hsd⟩, ?_⟩
    rw [sc.degree_eq_weightDegree red]
    change R.weightDegree (sc.weightEquiv (sc.weightEquiv.symm (fun i => (c i : ℤ)))) = q
    rw [sc.weightEquiv.apply_symm_apply]
    exact hdeg

include sc in
theorem cup_degree_support (q : ℕ) :
    G.Hq q ≠ ⊥ ↔
      ∃ c : Fin n → ℕ, R.DomSelfDual c ∧ (∑ i, (c i : ℤ) * R.fundDegree i) = q := by
  rw [ne_eq, ← Data.parity_zero_iff G q, ← ne_eq]
  exact sc.ext_degree_support red q

end SimplyConnected

/-- Adjoint character lattice: the roots span the full character lattice `F.P`. -/
def IsAdjoint (d : F.Data) : Prop :=
  Submodule.span ℤ (d.roots : Set F.P) = ⊤

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem IsAdjoint.odd_vanish {d : F.Data} (red : G.Reductive) (hadj : IsAdjoint d) :
    (∀ q : ℕ, Odd q → G.Hq q = ⊥) ∧ (∀ q : ℕ, Odd q → G.FirstExtq q = ⊥) :=
  d.root_lattice_odd red (by rw [hadj]; exact le_top)

theorem not_mem_root_lattice_of_odd_height {d : F.Data} (red : G.Reductive) {a : F.P}
    (hodd : Odd (d.height a)) : a ∉ Submodule.span ℤ (d.roots : Set F.P) := fun hmem =>
  (Int.not_even_iff_odd.mpr hodd) (d.root_span_even red hmem)

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- Polymorphic one-factor collapse lemma: given any algebra action `X` with a height
isomorphism `e : d.HeightIso X` and a `G`-stable subspace `P` whose associated graded
in `d.Cartan` is supported on a single weight `i₀ : d.Λ` of degree `q`, the leading-term
map induces a `G`-equivariant linear isomorphism `P ≃ₗ[K] d.nabla i₀.val`. -/
theorem unique_weight_height_iso {B : Type} [CommRing B] [Algebra K B]
    (d : F.Data) (X : G.AlgebraAction B) (P : Submodule K B)
    (hP : ∀ (g : G.Point K) (x : B), x ∈ P → X.act g x ∈ P)
    (e : d.HeightIso X) (q : ℕ) (i₀ : d.Λ)
    (huniq : ∀ i : d.Λ, d.degree i.val = q ↔ i = i₀)
    (hdeg : ∀ z : d.GrW X, e.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece X P z) :
    ∃ φ : ↥P ≃ₗ[K] ↥(d.nabla i₀.val),
      ∀ (g : G.Point K) (x : ↥P),
        φ ⟨X.act g x.val, hP g x.val x.property⟩ = inducedAct d.weights i₀.val g (φ x) := by
  let J := d.heightFiltration X
  let m₀ : ℤ := d.height i₀.val
  have hdrop : ∀ (k : ℤ) (x : B), x ∈ P → x ∈ d.W X.rep k → k ≠ m₀ → x ∈ d.W X.rep (k - 1) := by
    intro k x hxP hxk hne
    have hind : d.inducedPiece X P (d.leading X k x hxk) := by
      intro m
      by_cases hmk : m = k
      · subst hmk
        exact ⟨x, hxk, hxP, (J.component_term m ⟨x, hxk⟩).symm⟩
      · refine ⟨0, (d.W X.rep m).zero_mem, P.zero_mem, ?_⟩
        change J.term m 0 = J.component m (J.term k ⟨x, hxk⟩)
        rw [map_zero, J.component_other hmk]
    have hcdeg : e.equiv (d.leading X k x hxk) ∈ d.cartanPiece d.degree q :=
      (hdeg _).mpr hind
    have hcht : e.equiv (d.leading X k x hxk) ∈ d.cartanPiece d.height k :=
      (e.height k _).mpr ⟨⟨x, hxk⟩, rfl⟩
    have he0 : e.equiv (d.leading X k x hxk) = 0 := by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro i
      rcases eq_or_ne i i₀ with rfl | hi
      · exact hcht i (Ne.symm hne)
      · exact hcdeg i (mt (huniq i).mp hi)
    have hl0 : d.leading X k x hxk = 0 := e.equiv.injective (he0.trans (map_zero _).symm)
    exact (d.leading_zero_iff X hxk).mp hl0
  have hmem_m₀ : ∀ x ∈ P, x ∈ d.W X.rep m₀ := by
    intro x hxP
    obtain ⟨k, hxk⟩ := d.W_exhaustive X.rep x
    by_cases hle : k ≤ m₀
    · exact d.W_mono X.rep hle hxk
    · have aux : ∀ t : ℕ, ∀ m : ℤ, x ∈ d.W X.rep m → m - m₀ = (t : ℤ) → x ∈ d.W X.rep m₀ := by
        intro t
        induction t with
        | zero => intro m hxm ht; exact (show m = m₀ by omega) ▸ hxm
        | succ t ih => intro m hxm ht; exact ih (m - 1) (hdrop m x hxP hxm (by omega)) (by omega)
      exact aux (k - m₀).toNat k hxk (Int.toNat_of_nonneg (by omega)).symm
  have hbot : ∀ x ∈ P, x ∈ d.W X.rep (m₀ - 1) → x = 0 := by
    intro x hxP hxm
    by_contra hx0
    obtain ⟨a, ha⟩ := (d.split X.rep).exists_proj hx0
    have hlow : ∀ t : ℕ, ∀ m : ℤ, m < m₀ → x ∈ d.W X.rep m → x ∈ d.W X.rep (m - t) := by
      intro t
      induction t with
      | zero => intro m _ hxm; simpa using hxm
      | succ t ih =>
        intro m hlt hxm
        have := ih (m - 1) (by omega) (hdrop m x hxP hxm (ne_of_lt hlt))
        have heq : (m - 1 : ℤ) - (t : ℤ) = m - ((t + 1 : ℕ) : ℤ) := by push_cast; ring
        rwa [heq] at this
    have hbd_a : x ∈ d.W X.rep (d.height a - 1) := by
      by_cases hle : m₀ - 1 ≤ d.height a - 1
      · exact d.W_mono X.rep hle hxm
      · have := hlow ((m₀ - 1) - (d.height a - 1)).toNat (m₀ - 1) (by omega) hxm
        have heq : (m₀ - 1 : ℤ) - (((m₀ - 1) - (d.height a - 1)).toNat : ℤ) = d.height a - 1 := by
          rw [Int.toNat_of_nonneg (by omega)]; ring
        rwa [heq] at this
    exact ha ((d.split X.rep).bound hbd_a a (by change d.height a - 1 < d.height a; omega))
  let toW : ↥P →ₗ[K] J.space m₀ :=
    { toFun := fun x => ⟨x.val, hmem_m₀ x.val x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : ↥P →ₗ[K] ↥(d.nabla i₀.val) :=
    (d.cartanFamily.component i₀).comp (e.equiv.toLinearMap.comp ((J.term m₀).comp toW))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply hbot (x - y).val (x - y).property
    have hf0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hind : d.inducedPiece X P (J.term m₀ (toW (x - y))) := by
      intro m
      by_cases hmk : m = m₀
      · subst m
        exact ⟨(x - y).val, hmem_m₀ _ (x - y).property, (x - y).property,
          (J.component_term m₀ _).symm⟩
      · refine ⟨0, (d.W X.rep m).zero_mem, P.zero_mem, ?_⟩
        change J.term m 0 = J.component m (J.term m₀ _)
        rw [map_zero, J.component_other hmk]
    have hcdeg : e.equiv (J.term m₀ (toW (x - y))) ∈ d.cartanPiece d.degree q :=
      (hdeg _).mpr hind
    have he0 : e.equiv (J.term m₀ (toW (x - y))) = 0 := by
      apply Subtype.ext
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro i
      rcases eq_or_ne i i₀ with rfl | hi
      · exact congrArg Subtype.val hf0
      · exact hcdeg i (mt (huniq i).mp hi)
    have hl0 : J.term m₀ (toW (x - y)) = 0 := e.equiv.injective (he0.trans (map_zero _).symm)
    exact (J.term_zero_iff (toW (x - y))).mp hl0
  have hf_surj : Function.Surjective f := by
    intro y
    let c : d.Cartan := d.cartanFamily.incl i₀ y
    let z : d.GrW X := e.equiv.symm c
    have hcdeg : e.equiv z ∈ d.cartanPiece d.degree q := by
      rw [AlgEquiv.apply_symm_apply]
      intro i hi
      change (AddMonoidAlgebra.single i₀ y.val).coeff i = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by
        intro h; subst h; exact hi ((huniq i₀).mpr rfl))]
    have hcht : e.equiv z ∈ d.cartanPiece d.height m₀ := by
      rw [AlgEquiv.apply_symm_apply]
      intro i hi
      change (AddMonoidAlgebra.single i₀ y.val).coeff i = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by
        intro h; subst h; exact hi rfl)]
    obtain ⟨w, hw⟩ := (e.height m₀ z).mp hcht
    have hz_comp : J.component m₀ z = z := by rw [← hw, J.component_term]
    obtain ⟨x, hxm, hxP, hlead⟩ := ((hdeg z).mp hcdeg) m₀
    rw [hz_comp] at hlead
    refine ⟨⟨x, hxP⟩, ?_⟩
    change d.cartanFamily.component i₀ (e.equiv (d.leading X m₀ x (hmem_m₀ x hxP))) = y
    have hlead' : d.leading X m₀ x (hmem_m₀ x hxP) = z := hlead
    rw [hlead', AlgEquiv.apply_symm_apply]
    exact d.cartanFamily.component_incl i₀ y
  refine ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun g x => ?_⟩
  apply Subtype.ext
  funext y
  exact e.action m₀ x.val (hmem_m₀ x.val x.property) g i₀ y

/-- General one-factor collapse theorem on `Untwist.sub (G.FirstExtq q)`: if `i₀ : d.Λ`
is the unique self-dual dominant weight of degree `q`, there is a `G`-equivariant linear
isomorphism `Untwist.sub (G.FirstExtq q) ≃ₗ[K] d.nabla i₀.val`. -/
theorem unique_weight_ext_iso (red : G.Reductive) (d : F.Data) (q : ℕ) (i₀ : d.Λ)
    (huniq : ∀ i : d.Λ, d.degree i.val = q ↔ i = i₀) :
    ∃ φ : ↥(Untwist.sub (G.FirstExtq q)) ≃ₗ[K] ↥(d.nabla i₀.val),
      ∀ (g : G.Point K) (x : ↥(Untwist.sub (G.FirstExtq q))),
        φ ⟨(G.extUntwist red.smooth).act g x.val,
            ((G.extUntwist red.smooth).act_rep g x.val).symm ▸
              Data.ext_parity_stable red q g x.val x.property⟩ =
          inducedAct d.weights i₀.val g (φ x) := by
  obtain ⟨e, _, _, _, _, _, _, hdeg⟩ := d.ext_graded red
  exact unique_weight_height_iso d (G.extUntwist red.smooth) (Untwist.sub (G.FirstExtq q))
    (fun g x hx => ((G.extUntwist red.smooth).act_rep g x).symm ▸
      Data.ext_parity_stable red q g x hx)
    e q i₀ huniq (hdeg q)

/-- Same one-factor collapse on `Untwist.sub (G.Hq q)`. -/
theorem unique_weight_cup_iso (red : G.Reductive) (d : F.Data) (q : ℕ) (i₀ : d.Λ)
    (huniq : ∀ i : d.Λ, d.degree i.val = q ↔ i = i₀) :
    ∃ φ : ↥(Untwist.sub (G.Hq q)) ≃ₗ[K] ↥(d.nabla i₀.val),
      ∀ (g : G.Point K) (x : ↥(Untwist.sub (G.Hq q))),
        φ ⟨(G.cupUntwist red.smooth).act g x.val,
            ((G.cupUntwist red.smooth).act_rep g x.val).symm ▸
              Data.cup_parity_stable red q g x.val x.property⟩ =
          inducedAct d.weights i₀.val g (φ x) := by
  obtain ⟨e, hdeg⟩ := (CharTwo.theoremB K G red F d).cohomological
  exact unique_weight_height_iso d (G.cupUntwist red.smooth) (Untwist.sub (G.Hq q))
    (fun g x hx => ((G.cupUntwist red.smooth).act_rep g x).symm ▸
      Data.cup_parity_stable red q g x hx)
    e q i₀ huniq (hdeg q)

end Bridge
end
end CharTwo.DegreeTable
