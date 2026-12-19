import CharTwo.VertexOrbitRankArrows
import CharTwo.VertexOrbitCascade
import CharTwo.VertexBorelRadical
import CharTwo.SymbolIndexHighest

/-!
# Transversality of the Borel orbit on `V_- = g / Lie B` (Lemma 2.2, `eq:transverse`)

For every connected reductive group `G` over an algebraically closed field `K` of
characteristic two, every flag `F : G.Flag`, every `d : F.Data`, and every family
of nonzero negative cascade root vectors `E : d.cascade → G.lie` (`X = ∑ E i`):

* `Vminus F := G.lie ⧸ borelLie F` is the quotient `g / Lie B`, of dimension `d.N`.
* `unipotentLie F d = subgroupLie (F.T.rising d.twiceRho)` is `Lie U`, spanned by the
  positive root lines and complementary to `Lie T` inside `Lie B`.
* `L_K F E` is the `d.cascade.card`-dimensional subspace of `V_-` spanned by the
  images `Ē_i` of `E i`.
* `adImage F d E` is the image `(Lie U) · X̄` of `ad X` restricted to `Lie U`
  projected to `V_-`.
* **`transverse`**: `IsCompl (adImage F d E) (L_K F E)` — i.e., `V_- = (Lie U) · X̄ ⊕ L_K`.
-/
namespace CharTwo.Highest
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

/-- The Lie algebra `Lie B` of the positive Borel subgroup `F.plus`. -/
def borelLie (F : G.Flag) : Submodule K G.lie :=
  subgroupLie F.plus

/-- The quotient `V_- = g / Lie B`. -/
abbrev Vminus (F : G.Flag) : Type := G.lie ⧸ borelLie F

/-- The quotient projection `g → V_- = g / Lie B`. -/
def mkVminus (F : G.Flag) : G.lie →ₗ[K] Vminus F :=
  Submodule.mkQ (borelLie F)

/-- The Lie algebra `Lie U` of the unipotent radical `U = F.T.rising d.twiceRho`. -/
def unipotentLie (F : G.Flag) (d : F.Data) : Submodule K G.lie :=
  subgroupLie (F.T.rising d.twiceRho)

/-- The image `X̄` of `X = ∑ E i` in `V_-`. -/
def X_bar (F : G.Flag) {d : F.Data} (E : ↥d.cascade → G.lie) : Vminus F :=
  mkVminus F (∑ i, E i)

/-- The subspace `L_K = span { Ē_β | β ∈ K } ≤ V_-`. -/
def L_K (F : G.Flag) {d : F.Data} (E : ↥d.cascade → G.lie) : Submodule K (Vminus F) :=
  Submodule.span K (Set.range fun i => mkVminus F (E i))

/-- The image `(Lie U) · X̄ ≤ V_-` of `ad X` on `Lie U` projected to `V_-`. -/
def adImage [Algebra.FiniteType K A] (F : G.Flag) (d : F.Data) (E : ↥d.cascade → G.lie) :
    Submodule K (Vminus F) :=
  (unipotentLie F d).map ((mkVminus F).comp (G.model.ad (∑ i, E i)))

omit [CharP K 2] in
theorem borelLie_eq_hull [Algebra.FiniteType K A] (F : G.Flag) :
    borelLie F = (Hull.incl F.plus).tangent.range :=
  (Hull.tangent F.plus).symm

omit [CharP K 2] in
theorem unipotentLie_eq_hull [Algebra.FiniteType K A] (F : G.Flag) (d : F.Data) :
    unipotentLie F d = (Hull.incl (F.T.rising d.twiceRho)).tangent.range :=
  (Hull.tangent (F.T.rising d.twiceRho)).symm

omit [CharP K 2] in
/-- Conjugation by an element normalizing `B` preserves `subgroupLie B`. -/
theorem subgroupLie_localAd_mem {B : Subgroup (G.Point K)} {g : G.Point K}
    (hg : ∀ b ∈ B, g * b * g⁻¹ ∈ B) {v : G.lie} (hv : v ∈ subgroupLie B) :
    localAd g v ∈ subgroupLie B := by
  intro a ha
  change v.val.lin ((conjugate g⁻¹).pull a) = 0
  apply hv
  intro b hb
  rw [localAd_pull]
  exact ha _ (hg b hb)

omit [CharP K 2] in
/-- The positive Borel preserves `borelLie F` under `localAd`. -/
theorem borelLie_localAd_mem (F : G.Flag) {g : G.Point K} (hg : g ∈ F.plus)
    {v : G.lie} (hv : v ∈ borelLie F) :
    localAd g v ∈ borelLie F :=
  subgroupLie_localAd_mem (fun _ hb => F.plus.mul_mem (F.plus.mul_mem hg hb) (F.plus.inv_mem hg)) hv

omit [CharP K 2] in
/-- Induced linear action `Ad̄(b)` of `b ∈ B(K)` on `V_- = g / Lie B`. -/
def barAd (F : G.Flag) (g : G.Point K) (hg : g ∈ F.plus) : Vminus F →ₗ[K] Vminus F :=
  Submodule.mapQ (borelLie F) (borelLie F) (localAd g) fun _ hv => borelLie_localAd_mem F hg hv

omit [CharP K 2] in
theorem barAd_mk (F : G.Flag) {g : G.Point K} (hg : g ∈ F.plus) (v : G.lie) :
    barAd F g hg (mkVminus F v) = mkVminus F (localAd g v) := rfl

omit [CharP K 2] in
theorem barAd_one (F : G.Flag) (x : Vminus F) :
    barAd F 1 F.plus.one_mem x = x := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (mkVminus F) (localAd_one v)

omit [CharP K 2] in
theorem barAd_mul (F : G.Flag) {g h : G.Point K} (hg : g ∈ F.plus) (hh : h ∈ F.plus)
    (x : Vminus F) :
    barAd F (g * h) (F.plus.mul_mem hg hh) x = barAd F g hg (barAd F h hh x) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (mkVminus F) (localAd_mul g h v)

omit [CharP K 2] in
/-- The linear automorphism `Ad̄(b)` on `V_-` for `b ∈ B(K)`. -/
def barAdEquiv (F : G.Flag) (g : G.Point K) (hg : g ∈ F.plus) : Vminus F ≃ₗ[K] Vminus F :=
  LinearEquiv.ofLinearMap (barAd F g hg) (barAd F g⁻¹ (F.plus.inv_mem hg))
    (LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      exact congrArg (mkVminus F) (by rw [← localAd_mul, mul_inv_cancel, localAd_one]))
    (LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      exact congrArg (mkVminus F) (by rw [← localAd_mul, inv_mul_cancel, localAd_one]))

omit [CharP K 2] in
theorem torus_le_plus (F : G.Flag) : F.T.τ.range ≤ F.plus := by
  rw [← F.opposite]
  exact inf_le_left

omit [CharP K 2] in
theorem torus_normalizes_rising (F : G.Flag) (η : F.Y) (t : TorusPoints K F.rank)
    {u : G.Point K} (hu : u ∈ F.T.rising η) :
    F.T.τ t * u * (F.T.τ t)⁻¹ ∈ F.T.rising η := by
  intro a
  obtain ⟨p, hp0, hp⟩ := hu ((conjugate (F.T.τ t)⁻¹).pull a)
  have hε : G.ε ((conjugate (F.T.τ t)⁻¹).pull a) = G.ε a := by
    have h1 := localAd_pull (F.T.τ t) (1 : G.Point K) a
    rw [mul_one, mul_inv_cancel] at h1
    simpa only [Point.one_eval, Algebra.algebraMap_self_apply] using h1
  refine ⟨p, hp0.trans hε, fun z => ?_⟩
  have hcomm : F.T.τ (cocharacter η z) * F.T.τ t = F.T.τ t * F.T.τ (cocharacter η z) := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hcomm_inv : (F.T.τ t)⁻¹ * (F.T.τ (cocharacter η z))⁻¹ =
      (F.T.τ (cocharacter η z))⁻¹ * (F.T.τ t)⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, hcomm]
  have hconj : F.T.flow η z (F.T.τ t * u * (F.T.τ t)⁻¹) =
      F.T.τ t * F.T.flow η z u * (F.T.τ t)⁻¹ := by
    rw [F.T.flow_eq, F.T.flow_eq]
    calc
      F.T.τ (cocharacter η z) * (F.T.τ t * u * (F.T.τ t)⁻¹) * (F.T.τ (cocharacter η z))⁻¹
        = (F.T.τ (cocharacter η z) * F.T.τ t) * u *
            ((F.T.τ t)⁻¹ * (F.T.τ (cocharacter η z))⁻¹) := by group
      _ = (F.T.τ t * F.T.τ (cocharacter η z)) * u *
            ((F.T.τ (cocharacter η z))⁻¹ * (F.T.τ t)⁻¹) := by rw [hcomm, hcomm_inv]
      _ = F.T.τ t * (F.T.τ (cocharacter η z) * u * (F.T.τ (cocharacter η z))⁻¹) * (F.T.τ t)⁻¹ := by
          group
  rw [hconj, ← localAd_pull]
  exact hp z

/-- Any `F.T`-normalized subgroup Lie algebra is closed under `d.weightProj`. -/
theorem subgroupLie_weightProj_mem [Infinite K] [Algebra.FiniteType K A]
    (F : G.Flag) (d : F.Data) {B : Subgroup (G.Point K)}
    (hB : ∀ t : TorusPoints K F.rank, ∀ b ∈ B, F.T.τ t * b * (F.T.τ t)⁻¹ ∈ B)
    (a : F.P) {v : G.lie} (hv : v ∈ subgroupLie B) :
    d.weightProj a v ∈ subgroupLie B := by
  refine d.adSplit.proj_mem (S := subgroupLie B) ?_ hv a
  rintro _ ⟨t, rfl⟩ y hy
  exact subgroupLie_localAd_mem (hB t) hy

section ReductiveStructure

variable [IsAlgClosed K] [Algebra.FiniteType K A]
  (red : G.Reductive) (F : G.Flag) (d : F.Data)
include red

theorem borelLie_weightProj_neg_zero {v : G.lie} (hv : v ∈ borelLie F)
    {a : F.P} (ha : a ∈ d.roots) : d.weightProj (-a) v = 0 := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  have hmem : d.weightProj (-a) v ∈ borelLie F :=
    subgroupLie_weightProj_mem F d
      (fun t _ hb => F.plus.mul_mem (F.plus.mul_mem (torus_le_plus F ⟨t, rfl⟩) hb)
        (F.plus.inv_mem (torus_le_plus F ⟨t, rfl⟩)))
      (-a) hv
  by_contra hnz
  have hpos : -a ∈ d.roots := (d.positive (-a)).mpr
    ⟨neg_ne_zero.mpr ((d.positive a).mp ha).1, d.weightProj (-a) v, hmem, hnz,
      d.weightProj_weight (-a) v⟩
  exact rank.support.signed.asymmetric ha hpos

theorem borelLie_iff (v : G.lie) :
    v ∈ borelLie F ↔ ∀ a ∈ d.roots, d.weightProj (-a) v = 0 := by
  constructor
  · exact fun hv _ ha => borelLie_weightProj_neg_zero red F d hv ha
  · intro hneg
    let := red.domain
    obtain ⟨rank, hr⟩ := root_structure K G red F d
    let p := rank.rootGroups hr
    have hs : p.RootSpaces := rank.spaces hr
    apply d.weightProj_induction (borelLie F)
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      have ht : d.weightProj 0 v ∈ subgroupLie F.T.τ.range :=
        rank.central _ (d.weightProj_weight 0 v)
      exact Hull.lie_le (torus_le_plus F) ht
    · by_cases hnz : d.weightProj b v = 0
      · rw [hnz]; exact Submodule.zero_mem _
      · rcases rank.support b hb0 _ hnz (d.weightProj_weight b v) with hpos | hmn
        · obtain ⟨c, hc⟩ := hs.plus b hpos _ (d.weightProj_weight b v)
          rw [hc]
          exact Submodule.smul_mem _ c
            ((p.root b hpos).plus.vector_in fun x => ((p.root b hpos).positive x).1)
        · exfalso
          have h0 := hneg (-b) hmn
          rw [neg_neg] at h0
          exact hnz h0

theorem unipotentLie_disjoint_torus :
    Disjoint (unipotentLie F d) (subgroupLie F.T.τ.range) := by
  rw [Submodule.disjoint_def]
  intro v hvU hvT
  apply F.T.dChar_detect hvT
  intro a
  have hhalf : F.plus = F.T.half d.twiceRho := (d.halves red).1
  obtain ⟨z, hz⟩ := Hull.onto F.plus ((Torus.schemeProjection hhalf).pull (F.T.characterCoord a))
  have hevalT (t : TorusPoints K F.rank) : (F.T.τ t).eval z = (character a t : K) := by
    let mt : (Hull.scheme F.T.τ.range).Point K := Hull.member F.T.τ.range ⟨t, rfl⟩
    have h1 : (F.T.τ t).eval z =
        ((Torus.torusInto hhalf).point mt).eval (Hull.π F.plus z) := by
      change (F.T.τ t).eval z = ((Hull.incl F.plus).point ((Torus.torusInto hhalf).point mt)).eval z
      rw [Torus.torusInto_incl]
      rfl
    rw [h1, hz]
    change ((Torus.schemeProjection hhalf).point ((Torus.torusInto hhalf).point mt)).eval
        (F.T.characterCoord a) = _
    rw [Torus.schemeProjection_torus]
    exact F.T.charLift_eval a t
  have hevalU (u : G.Point K) (hu : u ∈ F.T.rising d.twiceRho) : u.eval (z - 1) = 0 := by
    let mu : (Hull.scheme (F.T.rising d.twiceRho)).Point K := Hull.member _ hu
    have h1 : u.eval z =
        ((Torus.risingInto hhalf).point mu).eval (Hull.π F.plus z) := by
      change u.eval z = ((Hull.incl F.plus).point ((Torus.risingInto hhalf).point mu)).eval z
      rw [Torus.risingInto_incl]
      rfl
    rw [map_sub, map_one, h1, hz]
    change ((Torus.schemeProjection hhalf).point ((Torus.risingInto hhalf).point mu)).eval
        (F.T.characterCoord a) - 1 = 0
    rw [Torus.schemeProjection_rising]
    change (1 : G.Point K).eval (F.T.charLift a) - 1 = 0
    rw [Point.one_eval, Algebra.algebraMap_self_apply, F.T.charLift_origin, sub_self]
  rw [F.T.dChar_eq hvT a hevalT]
  have hv1 : v.val.lin 1 = 0 := ((mem_lie _).mp v.property).one
  have hvsub : v.val.lin (z - 1) = 0 := hvU (z - 1) hevalU
  rw [map_sub, hv1, sub_zero] at hvsub
  exact hvsub

theorem unipotentLie_le_borelLie : unipotentLie F d ≤ borelLie F := by
  apply Hull.lie_le
  rw [(d.halves red).1]
  exact F.T.rising_half d.twiceRho

theorem unipotentLie_eq_span {p : d.RootGroups} (hs : p.RootSpaces) :
    unipotentLie F d =
      Submodule.span K (Set.range fun i : d.roots => (p.root i.val i.property).plus.vector) := by
  let := red.domain
  obtain ⟨rank, _⟩ := root_structure K G red F d
  apply le_antisymm
  · intro v hv
    apply d.weightProj_induction
      (Submodule.span K (Set.range fun i : d.roots => (p.root i.val i.property).plus.vector))
    intro b
    have hmemU : d.weightProj b v ∈ unipotentLie F d :=
      subgroupLie_weightProj_mem F d (torus_normalizes_rising F d.twiceRho) b hv
    by_cases hb0 : b = 0
    · subst hb0
      have h0 : d.weightProj 0 v = 0 :=
        Submodule.disjoint_def.mp (unipotentLie_disjoint_torus red F d) _ hmemU
          (rank.central _ (d.weightProj_weight 0 v))
      rw [h0]; exact Submodule.zero_mem _
    · by_cases hnz : d.weightProj b v = 0
      · rw [hnz]; exact Submodule.zero_mem _
      · rcases rank.support b hb0 _ hnz (d.weightProj_weight b v) with hpos | hmn
        · obtain ⟨c, hc⟩ := hs.plus b hpos _ (d.weightProj_weight b v)
          rw [hc]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨b, hpos⟩, rfl⟩)
        · exfalso
          have h0 := borelLie_weightProj_neg_zero red F d (unipotentLie_le_borelLie red F d hv) hmn
          rw [neg_neg] at h0
          exact hnz h0
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (p.root i.val i.property).plus.vector_in fun x =>
      ((p.root i.val i.property).plus.contracted _ (hs.support.positive i.val i.property) x).rising

theorem borelLie_eq_sup : borelLie F = subgroupLie F.T.τ.range ⊔ unipotentLie F d := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  apply le_antisymm
  · intro v hv
    apply d.weightProj_induction (subgroupLie F.T.τ.range ⊔ unipotentLie F d)
    intro b
    by_cases hb0 : b = 0
    · subst hb0
      exact Submodule.mem_sup_left (rank.central _ (d.weightProj_weight 0 v))
    · by_cases hnz : d.weightProj b v = 0
      · rw [hnz]; exact Submodule.zero_mem _
      · rcases rank.support b hb0 _ hnz (d.weightProj_weight b v) with hpos | hmn
        · obtain ⟨c, hc⟩ := hs.plus b hpos _ (d.weightProj_weight b v)
          rw [hc]
          refine Submodule.mem_sup_right (Submodule.smul_mem _ c ?_)
          rw [unipotentLie_eq_span red F d hs]
          exact Submodule.subset_span ⟨⟨b, hpos⟩, rfl⟩
        · exfalso
          have h0 := borelLie_weightProj_neg_zero red F d hv hmn
          rw [neg_neg] at h0
          exact hnz h0
  · exact sup_le (Hull.lie_le (torus_le_plus F)) (unipotentLie_le_borelLie red F d)

/-- Coordinate identification `(d.roots → K) ≃ₗ[K] V_-` via negative root vectors. -/
def VminusEquiv {p : d.RootGroups} (hs : p.RootSpaces) : (d.roots → K) ≃ₗ[K] Vminus F :=
  LinearEquiv.ofBijective
    ((mkVminus F).comp (Fintype.linearCombination K fun i : d.roots =>
      (p.root i.val i.property).minus.vector))
    ⟨by
      intro c₁ c₂ h
      have hdiff : Fintype.linearCombination K
          (fun i : d.roots => (p.root i.val i.property).minus.vector) (c₁ - c₂) ∈ borelLie F := by
        rw [← Submodule.ker_mkQ (borelLie F), LinearMap.mem_ker]
        change mkVminus F _ = 0
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr h
      have hsub : c₁ - c₂ = 0 := by
        funext i
        have h0 := borelLie_weightProj_neg_zero red F d hdiff i.property
        have hinj : Function.Injective (fun j : d.roots => -j.val) :=
          fun _ _ he => Subtype.ext (neg_injective he)
        rw [d.orbit_proj_same hinj (fun j => (p.root j.val j.property).minus.vector_weight)] at h0
        exact (smul_eq_zero.mp h0).resolve_right (hs.minus_nonzero i.property)
      exact sub_eq_zero.mp hsub,
    by
      intro q
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      have hcoord (i : d.roots) : ∃ c : K,
          d.weightProj (-i.val) v = c • (p.root i.val i.property).minus.vector :=
        hs.minus i.val i.property _ (d.weightProj_weight (-i.val) v)
      choose c hc using hcoord
      refine ⟨c, ?_⟩
      change mkVminus F (Fintype.linearCombination K _ c) = mkVminus F v
      rw [← sub_eq_zero, ← map_sub]
      change _ ∈ LinearMap.ker (Submodule.mkQ (borelLie F))
      rw [Submodule.ker_mkQ, borelLie_iff red F d]
      intro a ha
      have hinj : Function.Injective (fun j : d.roots => -j.val) :=
        fun _ _ he => Subtype.ext (neg_injective he)
      rw [map_sub,
        d.orbit_proj_same hinj (fun j => (p.root j.val j.property).minus.vector_weight) c ⟨a, ha⟩,
        ← hc ⟨a, ha⟩, sub_self]⟩

theorem finrank_Vminus : Module.finrank K (Vminus F) = d.N := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  have e := VminusEquiv red F d (rank.spaces hr)
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  rfl

omit red in
/-- Variant of `offSource_detect` testing only negative roots `b` (`-b ∈ d.roots`). -/
private theorem offSource_detect_neg {p : d.RootGroups} {S C : Finset F.P}
    {w : d.offCascade → K}
    (hc : Cascade d.coroot S C) (hs : d.Subsystem S)
    (hc' : C ⊆ d.cascade) (hw : ∀ i, w i ≠ 0 → i.val ∈ S)
    (he : ∀ a ∈ C, ∀ b, -b ∈ d.roots → Lattice.pair b (d.coroot a) = -1 →
      d.weightProj b (G.model.ad (∑ u ∈ C, p.vectors u) (d.offSource w)) = 0) :
    w = 0 := by
  induction hc with
  | empty =>
    funext i
    by_contra hn
    exact Finset.notMem_empty _ (hw i hn)
  | @step S C a high rest ih =>
    let g : d.Grade S a := ⟨hs, high⟩
    have hn : a ∉ C := by
      intro h
      have hh := (Finset.mem_filter.mp (rest.subset h)).2
      rw [g.two] at hh
      contradiction
    have hu : G.model.ad (∑ u ∈ insert a C, p.vectors u) (d.offSource w) =
        G.model.ad (p.vectors a) (d.offSource w) +
          G.model.ad (∑ u ∈ C, p.vectors u) (d.offSource w) := by
      rw [Finset.sum_insert hn, G.model.ad_symm, map_add,
        G.model.ad_symm _ (p.vectors a),
        G.model.ad_symm (d.offSource w) (∑ u ∈ C, p.vectors u)]
    have hh : ∀ i, w i ≠ 0 → i.val ∈ d.perp S a := by
      intro i hi
      have hiS := hw i hi
      refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
      by_contra hne0
      have hm : i.val ≠ a :=
        fun eq => (Finset.mem_sdiff.mp i.property).2 (eq ▸ hc' (Finset.mem_insert_self _ _))
      have hlo := g.nonneg hiS
      have hhi := g.one hiS hm
      have h₁ : Lattice.pair i.val (d.coroot a) = 1 := by omega
      have hneg : -(-a + i.val) ∈ d.roots := by
        rw [show -(-a + i.val) = a - i.val by abel]
        exact hs.sub (g.difference hiS hm hne0)
      have hpair : Lattice.pair (-a + i.val) (d.coroot a) = -1 := by
        rw [add_pair, neg_pair, g.two, h₁]; decide
      have hp := he a (Finset.mem_insert_self _ _) (-a + i.val) hneg hpair
      rw [hu, map_add, g.tail_zero p rest hw hpair, add_zero,
        d.weightProj_ad (p.vectors_weight g.root), d.offSource_proj, map_smul,
        p.vectors_eq g.root, G.model.ad_symm] at hp
      exact g.lower_injective (p.root _ g.root) hiS h₁ (d.offVector_spec i).2.2
        (d.offVector_spec i).2.1 ((smul_eq_zero.mp hp).resolve_left hi)
    apply ih (hs.perp a) (fun i hi => hc' (Finset.mem_insert_of_mem hi)) hh
    intro u hu' b hneg hb
    have h := he u (Finset.mem_insert_of_mem hu') b hneg hb
    rwa [hu, g.head_zero p hh, zero_add] at h

/-- `eq:transverse` for the canonical sum `p.orbitSum` of a `RootGroups` frame. -/
theorem transverse_rootGroups {p : d.RootGroups} (hs : p.RootSpaces) :
    IsCompl (adImage F d fun i => (p.member i).minus.vector)
      (L_K F fun i => (p.member i).minus.vector) := by
  let := G.finite_lie
  let X0 : G.lie := ∑ i : d.cascade, (p.member i).minus.vector
  have hX0 : X0 = p.orbitSum := p.orbitSum_eq.symm
  let fOff : (d.offCascade → K) →ₗ[K] Vminus F :=
    (mkVminus F).comp ((G.model.ad X0).comp d.offSource)
  let fLK : (d.cascade → K) →ₗ[K] Vminus F :=
    (mkVminus F).comp p.orbitMinus
  have had_eq : adImage F d (fun i => (p.member i).minus.vector) = fOff.range := by
    apply le_antisymm
    · rw [adImage, unipotentLie_eq_span red F d hs, Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i.val ∈ d.cascade
      · have hmem : G.model.ad X0 (p.root i.val i.property).plus.vector ∈ borelLie F := by
          rw [hX0]
          change G.model.ad p.orbitSum (p.member ⟨i.val, hi⟩).plus.vector ∈ borelLie F
          rw [p.orbitSum_plus hs]
          exact Hull.lie_le (torus_le_plus F) (p.member ⟨i.val, hi⟩).coroot_mem
        change mkVminus F (G.model.ad X0 (p.root i.val i.property).plus.vector) ∈ fOff.range
        have h0 : mkVminus F (G.model.ad X0 (p.root i.val i.property).plus.vector) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [h0]
        exact Submodule.zero_mem _
      · let j : d.offCascade := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
        obtain ⟨c, hc⟩ := hs.plus i.val i.property _ (d.offVector_spec j).2.2
        have hcnz : c ≠ 0 := fun hz => (d.offVector_spec j).2.1 (by rw [hc, hz, zero_smul])
        refine ⟨Pi.single j c⁻¹, ?_⟩
        change mkVminus F (G.model.ad X0 (d.offSource (Pi.single j c⁻¹))) =
          mkVminus F (G.model.ad X0 (p.root i.val i.property).plus.vector)
        have hsingle : d.offSource (Pi.single j c⁻¹) = (p.root i.val i.property).plus.vector := by
          classical
          rw [offSource, Fintype.linearCombination_apply,
            Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · rw [Pi.single_eq_same, hc, smul_smul, inv_mul_cancel₀ hcnz, one_smul]
          · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, zero_smul]
        rw [hsingle]
    · rintro _ ⟨w, rfl⟩
      change fOff w ∈ (unipotentLie F d).map _
      refine ⟨d.offSource w, ?_, rfl⟩
      rw [unipotentLie_eq_span red F d hs]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      have hj : j.val ∈ d.roots := (Finset.mem_sdiff.mp j.property).1
      obtain ⟨c, hc⟩ := hs.plus j.val hj _ (d.offVector_spec j).2.2
      rw [hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩)
  have hLK_eq : L_K F (fun i => (p.member i).minus.vector) = fLK.range := by
    rw [L_K]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      change mkVminus F (p.orbitMinus (Pi.single i 1)) = _
      have hsingle : p.orbitMinus (Pi.single i 1) = (p.member i).minus.vector := by
        classical
        rw [RootGroups.orbitMinus, Fintype.linearCombination_apply,
          Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [Pi.single_eq_same, one_smul]
        · intro k _ hki; rw [Pi.single_eq_of_ne hki, zero_smul]
      rw [hsingle]
    · rintro _ ⟨y, rfl⟩
      change mkVminus F (Fintype.linearCombination K _ y) ∈ _
      rw [Fintype.linearCombination_apply, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hpair_zero (w : d.offCascade → K) (y : d.cascade → K) (h : fOff w = fLK y) :
      w = 0 ∧ y = 0 := by
    have hmem : G.model.ad p.orbitSum (d.offSource w) - p.orbitMinus y ∈ borelLie F := by
      rw [← hX0, ← Submodule.Quotient.mk_eq_zero]
      change mkVminus F _ = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h
    have hw : w = 0 := by
      refine offSource_detect_neg F d (p := p) d.recursion hs.support.subsystem (Finset.Subset.refl _)
        (fun i _ => (Finset.mem_sdiff.mp i.property).1) ?_
      intro a ha b hneg hb
      have h0 := borelLie_weightProj_neg_zero red F d hmem hneg
      rw [neg_neg, map_sub] at h0
      have hy0 : d.weightProj b (p.orbitMinus y) = 0 := by
        have hblk := p.orbitBlockFrame_vanish (0, 0, y) ha hb
        simpa [RootGroups.orbitBlockFrame_apply] using hblk
      rw [hy0, sub_zero] at h0
      exact h0
    have hy : y = 0 := by
      rw [hw, map_zero, map_zero, zero_sub, Submodule.neg_mem_iff] at hmem
      funext i
      have h0 := borelLie_weightProj_neg_zero red F d hmem (d.recursion.subset i.property)
      have hblk := p.orbitBlockFrame_minus hs (0, 0, y) i
      simp only [RootGroups.orbitBlockFrame_apply, map_zero, zero_add] at hblk
      rw [hblk] at h0
      exact (smul_eq_zero.mp h0).resolve_right (hs.minus_nonzero (d.recursion.subset i.property))
    exact ⟨hw, hy⟩
  have hfOff_inj : Function.Injective fOff := by
    intro w₁ w₂ h
    have h0 : fOff (w₁ - w₂) = fLK 0 := by rw [map_sub, map_zero, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (hpair_zero (w₁ - w₂) 0 h0).1
  have hfLK_inj : Function.Injective fLK := by
    intro y₁ y₂ h
    have h0 : fOff 0 = fLK (y₁ - y₂) := by rw [map_zero, map_sub, eq_comm, sub_eq_zero]; exact h
    exact sub_eq_zero.mp (hpair_zero 0 (y₁ - y₂) h0).2
  have hdisj : Disjoint fOff.range fLK.range := by
    rw [Submodule.disjoint_def]
    rintro x ⟨w, rfl⟩ ⟨y, hy⟩
    rw [(hpair_zero w y hy.symm).1, map_zero]
  have hcodisj : Codisjoint fOff.range fLK.range := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank K fOff.range = d.N - d.cascade.card := by
      rw [LinearMap.finrank_range_of_inj hfOff_inj, Module.finrank_pi, Fintype.card_coe,
        d.offCascade_card]
    have h2 : Module.finrank K fLK.range = d.cascade.card := by
      rw [LinearMap.finrank_range_of_inj hfLK_inj, Module.finrank_pi, Fintype.card_coe]
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq fOff.range fLK.range
    rw [hdisj.eq_bot, finrank_bot, add_zero, h1, h2] at h3
    have hle : d.cascade.card ≤ d.N := Finset.card_le_card d.recursion.subset
    rw [h3, Nat.sub_add_cancel hle, finrank_Vminus red F d]
  rw [had_eq, hLK_eq]
  exact ⟨hdisj, hcodisj⟩

/-- The direct sum decomposition `(Lie U) · X̄ ⊕ L_K = V_-` (`eq:transverse`, Lemma 2.2)
for every connected reductive `G`, flag `F`, data `d`, and choice of nonzero negative
cascade root vectors `E`. -/
theorem transverse {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    IsCompl (adImage F d E) (L_K F E) := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  let strong := hs.support.strong p
  obtain ⟨t, ht⟩ := hE.translate hs strong
  have hX : localAd (F.T.τ t) (∑ i : d.cascade, (p.member i).minus.vector) = ∑ i, E i := by
    rw [← p.orbitSum_eq, RootGroups.orbitSum, p.tangent_sum strong]
    exact ht
  have htB : F.T.τ t ∈ F.plus := torus_le_plus F ⟨t, rfl⟩
  let eV : Vminus F ≃ₗ[K] Vminus F := barAdEquiv F (F.T.τ t) htB
  have had_map : (adImage F d fun i => (p.member i).minus.vector).map eV.toLinearMap =
      adImage F d E := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨localAd (F.T.τ t) v,
        subgroupLie_localAd_mem (fun _ hu => torus_normalizes_rising F d.twiceRho t hu) hv, ?_⟩
      change mkVminus F (G.model.ad (∑ i, E i) (localAd (F.T.τ t) v)) =
        barAd F (F.T.τ t) htB (mkVminus F (G.model.ad (∑ i, (p.member i).minus.vector) v))
      rw [barAd_mk, ← hX, localAd_ad]
    · rintro _ ⟨v, hv, rfl⟩
      have hv' : localAd (F.T.τ t⁻¹) v ∈ unipotentLie F d :=
        subgroupLie_localAd_mem (fun _ hu => torus_normalizes_rising F d.twiceRho t⁻¹ hu) hv
      refine ⟨mkVminus F (G.model.ad (∑ i, (p.member i).minus.vector) (localAd (F.T.τ t⁻¹) v)),
        ⟨localAd (F.T.τ t⁻¹) v, hv', rfl⟩, ?_⟩
      change barAd F (F.T.τ t) htB _ = mkVminus F (G.model.ad (∑ i, E i) v)
      rw [barAd_mk, ← localAd_ad, hX, ← localAd_mul, ← map_mul, mul_inv_cancel, map_one,
        localAd_one]
  have hLK_map : (L_K F fun i => (p.member i).minus.vector).map eV.toLinearMap = L_K F E := by
    rw [L_K, L_K, Submodule.map_span]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change barAd F (F.T.τ t) htB (mkVminus F (p.member i).minus.vector) ∈ _
      rw [barAd_mk, (p.member i).minus.vector_weight t, map_smul]
      obtain ⟨c, hc⟩ := hs.minus i.val (d.recursion.subset i.property) (E i) (hE i).2
      have hcnz : c ≠ 0 := fun hz => (hE i).1 (by rw [hc, hz, zero_smul])
      have hvec : (p.member i).minus.vector = c⁻¹ • E i := by
        rw [hc, smul_smul, inv_mul_cancel₀ hcnz, one_smul]
      change (character (-i.val) t : K) • mkVminus F (p.member i).minus.vector ∈ _
      rw [hvec, map_smul, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hs.minus i.val (d.recursion.subset i.property) (E i) (hE i).2
      have hch : (character (-i.val) t : K) ≠ 0 := Units.ne_zero _
      have heq : mkVminus F (E i) =
          (c * (character (-i.val) t : K)⁻¹) •
            eV (mkVminus F (p.member i).minus.vector) := by
        change mkVminus F (E i) = _ • barAd F (F.T.τ t) htB (mkVminus F (p.member i).minus.vector)
        rw [barAd_mk, (p.member i).minus.vector_weight t, map_smul, smul_smul,
          mul_assoc, inv_mul_cancel₀ hch, mul_one, ← map_smul, ← hc]
      dsimp only
      rw [heq]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨mkVminus F (p.member i).minus.vector, ⟨i, rfl⟩, rfl⟩)
  have hbase := transverse_rootGroups red F d hs
  rw [← had_map, ← hLK_map]
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have heq : b = a := eV.injective hab
    subst heq
    have h0 : b = 0 := Submodule.disjoint_def.mp hbase.1 b ha hb
    rw [h0, map_zero]
  · rw [codisjoint_iff, ← Submodule.map_sup, hbase.2.eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr eV.surjective

/-- Specialization of `transverse` to any `CascadeParameters` choice `r`. -/
theorem transverse_cascade (r : d.CascadeParameters) :
    IsCompl (adImage F d r.E) (L_K F r.E) :=
  transverse red F d (r.negative red)

/-- Dimension of `(Lie U) · X̄` equals `N - |K|` and dimension of `L_K` equals `|K|`. -/
theorem finrank_adImage_and_LK {E : ↥d.cascade → G.lie} (hE : d.NegativeVectors E) :
    Module.finrank K (adImage F d E) = d.N - d.cascade.card ∧
    Module.finrank K (L_K F E) = d.cascade.card := by
  let := G.finite_lie
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hs : p.RootSpaces := rank.spaces hr
  have hL : Module.finrank K (L_K F E) = d.cascade.card := by
    let f : (d.cascade → K) →ₗ[K] Vminus F :=
      (mkVminus F).comp (Fintype.linearCombination K E)
    have hrange : f.range = L_K F E := by
      rw [L_K]
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩
        change mkVminus F (Fintype.linearCombination K E y) ∈ _
        rw [Fintype.linearCombination_apply, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        change mkVminus F (Fintype.linearCombination K E (Pi.single i 1)) = _
        have hsingle : Fintype.linearCombination K E (Pi.single i 1) = E i := by
          classical
          rw [Fintype.linearCombination_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
          · rw [Pi.single_eq_same, one_smul]
          · intro k _ hki; rw [Pi.single_eq_of_ne hki, zero_smul]
        rw [hsingle]
    have hinj : Function.Injective f := by
      intro y₁ y₂ h
      have hmem : Fintype.linearCombination K E (y₁ - y₂) ∈ borelLie F := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change mkVminus F _ = 0
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr h
      have hsub : y₁ - y₂ = 0 := by
        funext i
        have h0 := borelLie_weightProj_neg_zero red F d hmem (d.recursion.subset i.property)
        have hi : Function.Injective (fun j : d.cascade => -j.val) :=
          fun _ _ he => Subtype.ext (neg_injective he)
        rw [d.orbit_proj_same hi (fun j => (hE j).2)] at h0
        exact (smul_eq_zero.mp h0).resolve_right (hE i).1
      exact sub_eq_zero.mp hsub
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_coe]
  have hcomp := transverse red F d hE
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (adImage F d E) (L_K F E)
  rw [hcomp.2.eq_top, hcomp.1.eq_bot, finrank_top, finrank_bot, add_zero,
    finrank_Vminus red F d, hL] at hsum
  exact ⟨by omega, hL⟩

end ReductiveStructure

end
end CharTwo.Highest
