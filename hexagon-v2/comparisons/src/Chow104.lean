import CharTwo.CascadeVector
import CharTwo.HighestBorel
import CharTwo.Intersection
import CharTwo.ScalarAdic
import CharTwo.SymbolCurve
import CharTwo.SymbolSmooth
import CharTwo.SymbolTranslations
import CharTwo.VertexRhoSquare
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.Expand
import PhaseTwo.ManuscriptChowGeneral
import PhaseTwo.ManuscriptChowIntegralFaces
import PhaseTwo.ManuscriptChowParams
import PhaseTwo.ManuscriptChowPrimeTheorem
import PhaseTwo.ManuscriptChowPrimeUnique
import PhaseTwo.ManuscriptChowProper
import PhaseTwo.ManuscriptChowTranslate
import PhaseTwo.ManuscriptNormalWeights
import PhaseTwo.OrbitGraded
import PhaseTwo.SpanWhole

/-!
# Section 10.4. Principal divisors and the graph-cone formula

This file uses the release cycle module, dimension convention and test threefold.

* `AffineDivisor.rational_eq_principal` compares the two relation submodules.
  `rational_iff_sum` gives the finite-sum form with one function per source.
* `GraphPullback.onPrimes_iff_cone_rule` compares moving with the normal-cone rule
  on arbitrary closed subschemes. `cone_descends` identifies the quotient maps.
* `GraphPullback.lemma10_4_cone` specializes to the three small diagrams. The test
  intersection has the full normal bundle over one reduced point. The nonzero
  pullback rules out a polynomial homotopy of this map to a constant.

All imports are from the release and its mathlib dependency. Endpoint types,
defining predicates and axiom audits are included for inspection.
-/

namespace PhaseTwo.ManuscriptChow.AffineDivisor
noncomputable section
open Algebra Cardinal
open scoped Classical Polynomial ENat
set_option autoImplicit false

variable {F R B A : Type} [Field F] [CommRing R] [CommRing B] [CommRing A]
  [Algebra F R] [Algebra F B] [Algebra F A]

/-!
## Divisors on integral closed subschemes of an affine scheme

Cycles and their coefficients are those of the release. A rational function lives
in the fraction field of the coordinate domain. Its order at a prime of relative
codimension one is computed in that domain's local ring, which need not be a DVR.
-/

section Principal

/-- The sources of ordinary rational equivalences in codimension three. -/
structure CodimTwo (F R : Type) [Field F] [CommRing R] [Algebra F R] where
  ideal : Ideal R
  prime : ideal.IsPrime
  dim : trdeg F (R ⧸ ideal) + 2 = trdeg F R

attribute [instance] CodimTwo.prime

abbrev Coord (W : CodimTwo F R) := R ⧸ W.ideal

/-- The ideal on the ambient scheme of the zero scheme of a regular function on W. -/
def zeroIdeal (W : CodimTwo F R) (a : Coord W) : Ideal R :=
  (Ideal.span {a}).comap (Ideal.Quotient.mk W.ideal)

theorem mem_zeroIdeal (W : CodimTwo F R) (a : Coord W) (x : R) :
    x ∈ zeroIdeal W a ↔ a ∣ Ideal.Quotient.mk W.ideal x :=
  Ideal.mem_span_singleton

theorem gt_zeroIdeal (W : CodimTwo F R) {a : Coord W} (ha : a ≠ 0) :
    W.ideal < zeroIdeal W a := by
  refine lt_of_le_not_ge (fun x hx => (mem_zeroIdeal _ _ x).mpr ?_) ?_
  · rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact dvd_zero _
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective a
  intro h
  exact ha (hx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
    (h ((mem_zeroIdeal _ _ x).mpr (hx.symm ▸ dvd_refl _)))))

variable [Algebra.FiniteType F R]

theorem quotient_dim_lt {I J : Ideal R} [I.IsPrime] (h : I < J) (hj : J ≠ ⊤) :
    trdeg F (R ⧸ J) < trdeg F (R ⧸ I) := by
  let _ := Ideal.Quotient.nontrivial_iff.mpr hj
  let q := Ideal.Quotient.factorₐ F h.le
  apply dimension_drop q
  · intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I x,rfl⟩
  intro hi
  apply h.not_ge
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem bound_of_gt (W : CodimTwo F R) {J : Ideal R} (h : W.ideal < J) :
    (codimThree F R).bound J := by
  by_cases ht : J = ⊤
  · exact Or.inl ht
  have hd := quotient_dim_lt (F := F) h ht
  have h1 : trdeg F (R ⧸ J) + 1 ≤ trdeg F (Coord W) := by
    obtain ⟨n,hn⟩ := lt_aleph0.mp (show trdeg F (R ⧸ J) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
    rw [hn,Cardinal.natCast_add_one_le_iff]
    exact hn ▸ hd
  right
  rw [← W.dim,show (3 : Cardinal.{0}) = 1 + 2 by norm_num,← add_assoc]
  exact add_le_add_left h1 _

theorem lower_of_gt {I J : Ideal R} [I.IsPrime] (hi : (codimThree F R).bound I)
    (h : I < J) : (codimThree F R).lower J := by
  by_cases ht : J = ⊤
  · exact Or.inl ht
  have hd := quotient_dim_lt (F := F) h ht
  have he := (Cardinal.add_lt_add_iff_of_right_lt_aleph0
    (show (3 : Cardinal.{0}) < ℵ₀ by simp)).mpr hd
  exact Or.inr (he.trans_le (hi.resolve_left (Ideal.IsPrime.ne_top inferInstance)))

/-- The effective divisor of a nonzero element of the coordinate domain, pushed to X. -/
def zeros (W : CodimTwo F R) (a : Coord W) (ha : a ≠ 0) : IntegralCycles F R :=
  fundamental F (zeroIdeal W a) (bound_of_gt W (gt_zeroIdeal W ha))

theorem zeros_mass (W : CodimTwo F R) (a : Coord W) (ha : a ≠ 0) (P : Component F R) :
    ∃ n : ℕ, mass (P.val.primeCompl.map (Ideal.Quotient.mk W.ideal)) (Ideal.span {a}) = n ∧
      zeros W a ha P = n := by
  have hs (y : Coord W) : ∃ x, y - Ideal.Quotient.mk W.ideal x ∈ Ideal.span {a} := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x,by rw [sub_self]; exact Ideal.zero_mem _⟩
  rw [← transfer_mass _ _ hs]
  exact measures F _ (bound_of_gt W (gt_zeroIdeal W ha)) P

theorem zeros_off (W : CodimTwo F R) (a : Coord W) (ha : a ≠ 0) (P : Component F R)
    (hp : ¬ W.ideal ≤ P.val) : zeros W a ha P = 0 := by
  obtain ⟨n,hn,he⟩ := measures F _ (bound_of_gt W (gt_zeroIdeal W ha)) P
  rw [mult_off _ (fun h => hp ((gt_zeroIdeal W ha).le.trans h))] at hn
  exact he.trans (by exact_mod_cast hn.symm)

omit [Algebra.FiniteType F R] in
theorem image_prime (W : CodimTwo F R) (P : Component F R) (hp : W.ideal ≤ P.val) :
    (P.val.map (Ideal.Quotient.mk W.ideal)).IsPrime := by
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  exact fun _ hx => hp (Ideal.Quotient.eq_zero_iff_mem.mp hx)

omit [Algebra.FiniteType F R] in
theorem image_complement (W : CodimTwo F R) (P : Component F R) (hp : W.ideal ≤ P.val) :
    let _ := image_prime W P hp
    P.val.primeCompl.map (Ideal.Quotient.mk W.ideal) =
      (P.val.map (Ideal.Quotient.mk W.ideal)).primeCompl := by
  intro inst
  let q := Ideal.Quotient.mk W.ideal
  have hk : RingHom.ker q ≤ P.val := fun _ hx => hp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have he : (P.val.map q).comap q = P.val := by
    rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective, sup_eq_left.mpr hk]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact fun hx' => hx (he ▸ (show x ∈ (P.val.map q).comap q from hx'))
  intro hy
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x,fun hx => hy (Ideal.mem_map_of_mem q hx),rfl⟩

/-- Local length on the source of the divisor, retaining all multiplicities. -/
def localLength (p : Ideal B) [p.IsPrime] (a : B) : ℕ∞ :=
  Module.length (Localization.AtPrime p)
    (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a})

theorem zeros_length (W : CodimTwo F R) (a : Coord W) (ha : a ≠ 0)
    (P : Component F R) (hp : W.ideal ≤ P.val) :
    let _ := image_prime W P hp
    ∃ n : ℕ, localLength (P.val.map (Ideal.Quotient.mk W.ideal)) a = n ∧
      zeros W a ha P = n := by
  intro inst
  obtain ⟨n,hn,he⟩ := zeros_mass W a ha P
  rw [image_complement W P hp,mass,Ideal.map_span,Set.image_singleton] at hn
  exact ⟨n,hn,he⟩

theorem zeros_mul (W : CodimTwo F R) {a b : Coord W} (ha : a ≠ 0) (hb : b ≠ 0) :
    zeros W (a*b) (mul_ne_zero ha hb) = zeros W a ha + zeros W b hb := by
  ext P
  obtain ⟨n,hn,en⟩ := zeros_mass W a ha P
  obtain ⟨m,hm,em⟩ := zeros_mass W b hb P
  obtain ⟨k,hk,ek⟩ := zeros_mass W (a*b) (mul_ne_zero ha hb) P
  have hr : residual (Ideal.span {a*b}) a = Ideal.span {b} := by
    ext x
    change a*x ∈ Ideal.span {a*b} ↔ _
    rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton,mul_dvd_mul_iff_left ha]
  have hc : cut (Ideal.span {a*b}) a = Ideal.span {a} :=
    sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton.mpr (dvd_mul_right a b)))
  rw [mass_split _ _ a,hr,hc,hm,hn,add_comm] at hk
  rw [Finsupp.add_apply,em,en,ek]
  exact_mod_cast hk.symm

/-- A point occurring on W is of relative codimension one, even if W is singular. -/
theorem relative_codim_one (W : CodimTwo F R) (P : Component F R)
    (hp : W.ideal ≤ P.val) :
    W.ideal < P.val ∧ ∀ I : Ideal R, I.IsPrime → W.ideal < I → I < P.val → False := by
  constructor
  · refine lt_of_le_of_ne hp fun e => ?_
    have hd := W.dim
    rw [e] at hd
    exact ((Cardinal.add_lt_add_iff_of_left_lt_aleph0
      (show trdeg F (R ⧸ P.val) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)).mpr
        (show (2 : Cardinal.{0}) < 3 by norm_num)).ne (hd.trans P.property.2.symm)
  intro I hI hw h
  exact smaller_off P (lower_of_gt (bound_of_gt W hw) h) le_rfl

abbrev FunctionField (W : CodimTwo F R) := FractionRing (Coord W)

abbrev frac (W : CodimTwo F R) := algebraMap (Coord W) (FunctionField W)

omit [Algebra.FiniteType F R] in
theorem fraction_exists (W : CodimTwo F R) (f : (FunctionField W)ˣ) :
    ∃ a b : Coord W, a ≠ 0 ∧ b ≠ 0 ∧ frac W a / frac W b = f.val := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (Coord W) f.val
  refine ⟨a,b,?_,nonZeroDivisors.ne_zero hb,h⟩
  rintro rfl
  rw [map_zero,zero_div] at h
  exact f.ne_zero h.symm

omit [Algebra.FiniteType F R] in
theorem frac_ne_zero (W : CodimTwo F R) {a : Coord W} (ha : a ≠ 0) :
    frac W a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Coord W) (FunctionField W))).mpr ha

def ratio (W : CodimTwo F R) {a b : Coord W} (ha : a ≠ 0) (hb : b ≠ 0) :
    (FunctionField W)ˣ :=
  Units.mk0 (frac W a / frac W b) (div_ne_zero (frac_ne_zero W ha) (frac_ne_zero W hb))

/-- An intrinsic divisor test using only local lengths on W and equality in its
function field. The witnesses are ordinary natural numbers, so neither length
can be infinite. All presentations of the rational function are tested. -/
def IsDivisor (W : CodimTwo F R) (f : (FunctionField W)ˣ) (z : IntegralCycles F R) : Prop :=
  (∀ P : Component F R, ¬ W.ideal ≤ P.val → z P = 0) ∧
  ∀ (a b : Coord W), a ≠ 0 → b ≠ 0 → frac W a / frac W b = f.val →
    ∀ (P : Component F R) (hp : W.ideal ≤ P.val),
      let _ := image_prime W P hp
      let p := P.val.map (Ideal.Quotient.mk W.ideal)
      ∃ n m : ℕ, localLength p a = n ∧ localLength p b = m ∧ z P = (n : ℤ) - m

omit [Algebra.FiniteType F R] in
theorem IsDivisor.unique {W : CodimTwo F R} {f : (FunctionField W)ˣ} {z w : IntegralCycles F R}
    (hz : IsDivisor W f z) (hw : IsDivisor W f w) : z = w := by
  obtain ⟨a,b,ha,hb,he⟩ := fraction_exists W f
  ext P
  by_cases hp : W.ideal ≤ P.val
  · obtain ⟨n,m,hn,hm,h⟩ := hz.2 a b ha hb he P hp
    obtain ⟨n',m',hn',hm',h'⟩ := hw.2 a b ha hb he P hp
    rw [h,h',show n = n' by exact_mod_cast hn.symm.trans hn',
      show m = m' by exact_mod_cast hm.symm.trans hm']
  exact (hz.1 P hp).trans (hw.1 P hp).symm

theorem difference_eq (W : CodimTwo F R) {a b c d : Coord W}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : frac W a / frac W b = frac W c / frac W d) :
    zeros W a ha - zeros W b hb = zeros W c hc - zeros W d hd := by
  have he : a*d = c*b := by
    apply IsFractionRing.injective (Coord W) (FunctionField W)
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (frac_ne_zero W hb) (frac_ne_zero W hd)).mp h
  rw [sub_eq_sub_iff_add_eq_add,← zeros_mul,← zeros_mul]
  have heq (x y : Coord W) (hx : x ≠ 0) (hy : y ≠ 0) (e : x = y) :
      zeros W x hx = zeros W y hy := by subst y; rfl
  exact heq _ _ _ _ he

theorem difference_isDivisor (W : CodimTwo F R) (f : (FunctionField W)ˣ)
    {a b : Coord W} (ha : a ≠ 0) (hb : b ≠ 0) (he : frac W a / frac W b = f.val) :
    IsDivisor W f (zeros W a ha - zeros W b hb) := by
  constructor
  · intro P hp
    rw [Finsupp.sub_apply,zeros_off W _ ha P hp,zeros_off W _ hb P hp,sub_self]
  intro c d hc hd h P hp inst p
  obtain ⟨n,hn,en⟩ := zeros_length W c hc P hp
  obtain ⟨m,hm,em⟩ := zeros_length W d hd P hp
  refine ⟨n,m,hn,hm,?_⟩
  rw [difference_eq W ha hb hc hd (he.trans h.symm),Finsupp.sub_apply,en,em]

theorem existsUnique_divisor (W : CodimTwo F R) (f : (FunctionField W)ˣ) :
    ∃! z, IsDivisor W f z := by
  obtain ⟨a,b,ha,hb,he⟩ := fraction_exists W f
  have h := difference_isDivisor W f ha hb he
  exact ⟨_,h,fun _ g => g.unique h⟩

def divisor (W : CodimTwo F R) (f : (FunctionField W)ˣ) : IntegralCycles F R :=
  (existsUnique_divisor W f).exists.choose

theorem divisor_spec (W : CodimTwo F R) (f : (FunctionField W)ˣ) :
    IsDivisor W f (divisor W f) :=
  (existsUnique_divisor W f).exists.choose_spec

theorem divisor_eq (W : CodimTwo F R) (f : (FunctionField W)ˣ)
    {a b : Coord W} (ha : a ≠ 0) (hb : b ≠ 0) (he : frac W a / frac W b = f.val) :
    divisor W f = zeros W a ha - zeros W b hb :=
  (divisor_spec W f).unique (difference_isDivisor W f ha hb he)

variable (F R) in
/-- The ordinary rational-equivalence subgroup in the release's cycle module. -/
def principal : Submodule ℤ (IntegralCycles F R) :=
  Submodule.span ℤ {z | ∃ (W : CodimTwo F R) (f : (FunctionField W)ˣ), IsDivisor W f z}

theorem divisor_mem (W : CodimTwo F R) (f : (FunctionField W)ˣ) :
    divisor W f ∈ principal F R :=
  Submodule.subset_span ⟨W,f,divisor_spec W f⟩

variable (F R) in
abbrev OrdinaryChow := IntegralCycles F R ⧸ principal F R

#print axioms existsUnique_divisor
#print axioms divisor_eq
#print axioms relative_codim_one

end Principal

/-!
## Exact indexing of the ordinary local orders

The release grades cycles by absolute dimension. Every height-one prime
of the coordinate domain of W gives a component in that grading. To see
this for each branch of a hypersurface, take a closed point avoiding the
other branches and apply the local parameter bound there.
-/

section HeightOne

/-- Explicit height-one condition for a prime of a domain. -/
def HeightOne (p : Ideal A) : Prop :=
  p ≠ ⊥ ∧ ∀ q : Ideal A, q.IsPrime → q < p → q = ⊥

theorem isolate_branch [IsNoetherianRing A] [IsJacobsonRing A] {p : Ideal A} [hp : p.IsPrime]
    (h : HeightOne p) {x : A} (hne : x ≠ 0) :
    ∃ M : Ideal A, M.IsMaximal ∧ p ≤ M ∧
      ∀ Q : Ideal A, Q.IsPrime → Ideal.span {x} ≤ Q → Q < M → p ≤ Q := by
  obtain ⟨s,hs,he⟩ := through ⊤ (Ideal.span {x})
  have choose_factor (Q : Ideal A) : ∃ t : A, t ∉ p ∧ (Q ≤ p ∨ t ∈ Q) := by
    by_cases hq : Q ≤ p
    · exact ⟨1,fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h),Or.inl hq⟩
    obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hq
    exact ⟨a,ha',Or.inr ha⟩
  choose t ht using choose_factor
  have hu : ∏ Q ∈ s, t Q ∉ p := by
    intro hh
    obtain ⟨Q,_,hq⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
    exact (ht Q).1 hq
  have hj : p.jacobson = p := by rw [← Ideal.radical_eq_jacobson,hp.radical]
  obtain ⟨M,⟨hm,hM⟩,h'⟩ := Ideal.eq_jacobson_iff_notMem.mp hj _ hu
  refine ⟨M,hM,hm,fun Q hQ hx' hq => ?_⟩
  obtain ⟨T,hT,hTQ⟩ := he Q hQ hx' (hq.trans_le le_top)
  rcases (ht T).2 with le|hm'
  · have hTp : T = p := by
      by_contra ne
      have hxT := (Ideal.span_singleton_le_iff_mem _).mp (hs T hT).2.1
      rw [h.2 T (hs T hT).1 (lt_of_le_of_ne le ne),Ideal.mem_bot] at hxT
      exact hne hxT
    rwa [← hTp]
  exact False.elim (h' (M.mem_of_dvd (Finset.dvd_prod_of_mem t hT) (hq.le (hTQ hm'))))

variable (F) in
theorem height_one_dimension [IsDomain A] [Algebra.FiniteType F A]
    (p : Ideal A) [p.IsPrime] (h : HeightOne p) :
    trdeg F A = trdeg F (A ⧸ p) + 1 := by
  let _ := Algebra.FiniteType.isNoetherianRing F A
  let _ := isJacobsonRing_of_finiteType (A := F) (B := A)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  obtain ⟨M,hM,hm,he⟩ := isolate_branch h hne
  obtain ⟨n,hn⟩ := lt_aleph0.mp (show trdeg F (A ⧸ p) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
  obtain ⟨l,hl,hs,hp⟩ := short_list F M n (Ideal.span {x})
    (fun Q hQ hI hlt => (dim_le F (he Q hQ hI hlt)).trans hn.le)
  have hi : Isolated M (x::l) := by
    refine ⟨by simp [hm hx];exact hs,fun Q hQ hlt hv => ?_⟩
    exact hp Q hQ ((Ideal.span_singleton_le_iff_mem _).mpr (hv x (by simp))) hlt
      (fun y hy => hv y (List.mem_cons_of_mem _ hy))
  have hd := local_bound F hi
  rw [List.length_cons,hl,Nat.cast_succ,← hn] at hd
  refine le_antisymm hd ?_
  have hu : ¬ Function.Injective (Ideal.Quotient.mkₐ F p) := by
    intro hinj
    exact hne (hinj ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans (map_zero _).symm))
  rw [hn,Cardinal.natCast_add_one_le_iff,← hn]
  exact dimension_drop _ (Ideal.Quotient.mkₐ_surjective F p) hu

#print axioms height_one_dimension

variable [Algebra.FiniteType F R]

/-- The indices actually used in the coefficients are height-one primes
in the coordinate domain of W. -/
theorem source_height_one (W : CodimTwo F R) (P : Component F R) (hp : W.ideal ≤ P.val) :
    HeightOne (P.val.map (Ideal.Quotient.mk W.ideal)) := by
  let q := Ideal.Quotient.mk W.ideal
  let e := Ideal.orderEmbeddingOfSurjective q Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q ≤ P.val := fun _ hx => hp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have hP : e (P.val.map q) = P.val := by
    change (P.val.map q).comap q = P.val
    rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,sup_eq_left.mpr hk]
  have hw : e ⊥ = W.ideal := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨hlt,hh⟩ := relative_codim_one W P hp
  constructor
  · intro he
    exact hlt.ne (hw.symm.trans ((congrArg e he.symm).trans hP))
  intro p hq h
  by_contra ne
  apply hh (p.comap q) (Ideal.comap_isPrime _ _)
  · exact hw.ge.trans_lt (e.strictMono (bot_lt_iff_ne_bot.mpr ne))
  exact (e.strictMono h).trans_eq hP

/-- Every height-one prime of W occurs exactly once. -/
theorem index_height_one (W : CodimTwo F R) (p : Ideal (Coord W)) [p.IsPrime]
    (hp : HeightOne p) :
    ∃! P : Component F R, W.ideal ≤ P.val ∧ P.val.map (Ideal.Quotient.mk W.ideal) = p := by
  let q := Ideal.Quotient.mk W.ideal
  let u := (Ideal.Quotient.mkₐ F p).comp (Ideal.Quotient.mkₐ F W.ideal)
  have hu : Function.Surjective u :=
    (Ideal.Quotient.mkₐ_surjective F p).comp (Ideal.Quotient.mkₐ_surjective F W.ideal)
  have he : RingHom.ker u = p.comap q := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hd : trdeg F (R ⧸ RingHom.ker u) = trdeg F (Coord W ⧸ p) :=
    (Ideal.quotientKerAlgEquivOfSurjective hu).trdeg_eq
  have hl : trdeg F (R ⧸ RingHom.ker u) + 3 = trdeg F R := by
    rw [hd,← W.dim,show (3 : Cardinal.{0}) = 1+2 by norm_num,← add_assoc]
    exact congrArg (· + 2) (height_one_dimension F p hp).symm
  let P : Component F R := ⟨RingHom.ker u,RingHom.ker_isPrime _,hl⟩
  have hv : P.val = p.comap q := he
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · rw [hv]
    intro x hx
    change q x ∈ p
    rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact p.zero_mem
  · rw [hv]
    exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  rintro Q ⟨hQ,hq⟩
  apply Subtype.ext
  have hk : RingHom.ker q ≤ Q.val := fun _ hx => hQ (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  rw [hv,← hq,Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
    sup_eq_left.mpr hk]

theorem IsDivisor.order_at {W : CodimTwo F R} {f : (FunctionField W)ˣ}
    {z : IntegralCycles F R} (hz : IsDivisor W f z)
    (p : Ideal (Coord W)) [p.IsPrime] (hp : HeightOne p) :
    ∃ P : Component F R, P.val = p.comap (Ideal.Quotient.mk W.ideal) ∧
      ∀ (a b : Coord W), a ≠ 0 → b ≠ 0 → frac W a / frac W b = f.val →
        ∃ n m : ℕ, localLength p a = n ∧ localLength p b = m ∧ z P = (n : ℤ) - m := by
  obtain ⟨P,⟨hle,he⟩,_⟩ := index_height_one W p hp
  let q := Ideal.Quotient.mk W.ideal
  have hk : RingHom.ker q ≤ P.val := fun _ hx => hle (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  refine ⟨P,?_,?_⟩
  · rw [← he,Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,sup_eq_left.mpr hk]
  subst p
  exact fun a b ha hb h => hz.2 a b ha hb h P hle

#print axioms source_height_one
#print axioms index_height_one
#print axioms IsDivisor.order_at

end HeightOne

/-!
## One equation for a horizontal prime, up to a vertical residual term

The base is an arbitrary Noetherian domain. No factorization or normality
hypothesis is imposed. Subtraction of leading terms takes place over the base.
-/

section Polynomial

open Polynomial

variable [IsDomain B] {K : Ideal B[X]} {p : B[X]}

/-- A least-degree nonzero member of an ideal. -/
def LeastEquation (K : Ideal B[X]) (p : B[X]) : Prop :=
  p ∈ K ∧ p ≠ 0 ∧ ∀ g ∈ K, g ≠ 0 → p.natDegree ≤ g.natDegree

omit [IsDomain B] in
theorem leastEquation_exists (hK : K ≠ ⊥) : ∃ p, LeastEquation K p := by
  obtain ⟨p,hp,hp'⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt (bot_lt_iff_ne_bot.mpr hK))
  have h : ∃ n : ℕ, ∃ f ∈ K, f ≠ 0 ∧ f.natDegree = n := ⟨_,p,hp,hp',rfl⟩
  obtain ⟨f,hf,hn,hd⟩ := Nat.find_spec h
  exact ⟨f,hf,hn,fun g hg hg' => hd.le.trans (Nat.find_min' h ⟨g,hg,hg',rfl⟩)⟩

theorem LeastEquation.eval_ne [K.IsPrime] (h : LeastEquation K p) {a : B}
    (ha : X - C a ∉ K) : p.eval a ≠ 0 := by
  intro he
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot p a from he)
  have hg0 : g ≠ 0 := fun e => h.2.1 (hg.trans (by rw [e,mul_zero]))
  have hgK : g ∈ K := (Ideal.IsPrime.mem_or_mem inferInstance
    (show (X - C a) * g ∈ K from hg ▸ h.1)).resolve_left ha
  have hh := h.2.2 g hgK hg0
  rw [hg,natDegree_mul (X_sub_C_ne_zero _) hg0,natDegree_X_sub_C] at hh
  omega

/-- A fixed nonzero scalar suffices to saturate, since residual ideals satisfy ACC. -/
theorem saturated_residual [IsNoetherianRing B[X]] (I : Ideal B[X]) :
    ∃ s : B, s ≠ 0 ∧ ∀ a : B, a ≠ 0 → RegularOn (C a) (residual I (C s)) := by
  let S : Set (Ideal B[X]) := {L | ∃ s : B, s ≠ 0 ∧ L = residual I (C s)}
  obtain ⟨L,⟨s,hs,rfl⟩,hm⟩ := wellFounded_gt.has_min S ⟨_,1,one_ne_zero,rfl⟩
  refine ⟨s,hs,fun a ha g hg => ?_⟩
  have hi : residual I (C s) ≤ residual I (C (s*a)) := by
    intro x hx
    change C (s*a) * x ∈ I
    rw [map_mul,mul_assoc,mul_left_comm]
    exact I.mul_mem_left _ hx
  have he := hi.eq_of_not_lt (hm _ ⟨s*a,mul_ne_zero hs ha,rfl⟩)
  rw [he]
  change C (s*a) * g ∈ I
  rw [map_mul,mul_assoc]
  exact hg

/-- After scalar saturation the least-degree equation generates the entire prime. -/
theorem LeastEquation.residual_eq [IsNoetherianRing B[X]] [K.IsPrime]
    (h : LeastEquation K p) (hK : ∀ a : B, a ≠ 0 → C a ∉ K) :
    ∃ s : B, s ≠ 0 ∧ residual (Ideal.span {p}) (C s) = K := by
  let I := Ideal.span {p}
  obtain ⟨s,hs,hr⟩ := saturated_residual I
  let L := residual I (C s)
  have hpL : p ∈ L := I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨s,hs,le_antisymm ?_ ?_⟩
  · intro g hg
    have hle : I ≤ K := (Ideal.span_singleton_le_iff_mem _).mpr h.1
    exact (Ideal.IsPrime.mem_or_mem inferInstance (hle hg)).resolve_left (hK _ hs)
  by_contra hbad
  obtain ⟨g,hg,hg'⟩ := IsConcreteLE.not_le_iff_exists.mp hbad
  have bad : ∃ n : ℕ, ∃ q ∈ K, q ∉ L ∧ q.natDegree = n := ⟨_,g,hg,hg',rfl⟩
  obtain ⟨q,hq,hqL,hd⟩ := Nat.find_spec bad
  have hq0 : q ≠ 0 := fun he => hqL (he ▸ L.zero_mem)
  have hle := h.2.2 q hq hq0
  have hpos : 0 < q.natDegree := by
    by_contra! hn
    have he := eq_C_of_natDegree_le_zero hn
    exact hK _ (fun hz => hq0 (he.trans (by rw [hz,map_zero]))) (he ▸ hq)
  have hd' := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hle hpos
  rw [hd] at hd'
  apply Nat.find_min bad hd'
  refine ⟨_,K.sub_mem (K.mul_mem_left _ hq) (K.mul_mem_left _ h.1),?_,rfl⟩
  intro he
  apply hqL
  apply hr _ (leadingCoeff_ne_zero.mpr h.2.1)
  change p.cancelLeads q ∈ L at he
  rw [cancelLeads,tsub_eq_zero_iff_le.mpr hle,pow_zero,mul_one] at he
  exact (L.sub_mem_iff_left (L.mul_mem_left _ hpL)).mp he

/-- If one regular face already equals the contraction, all specializations
of any equation in the ideal are in that contraction. This detects cylinders. -/
theorem eval_mem_all {a : B} (hr : RegularOn (X - C a) K)
    (h : ∀ p ∈ K, C (p.eval a) ∈ K) (b : B) (p : B[X]) (hp : p ∈ K) :
    C (p.eval b) ∈ K := by
  induction p using (measure (fun g : B[X] => g.natDegree)).wf.induction with
  | h p ih =>
    obtain ⟨q,hq⟩ := (show X - C a ∣ p - C (p.eval a) from X_sub_C_dvd_sub_C_eval)
    have hqK : q ∈ K := hr _ (hq ▸ K.sub_mem hp (h p hp))
    have hq' : C (q.eval b) ∈ K := by
      by_cases he : q = 0
      · rw [he,eval_zero,map_zero]
        exact K.zero_mem
      apply ih q _ hqK
      have hd := natDegree_sub_le p (C (p.eval a))
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) he,natDegree_X_sub_C,natDegree_C,
        max_eq_left (Nat.zero_le _)] at hd
      change q.natDegree < p.natDegree
      omega
    have he := congrArg (fun g : B[X] => C (g.eval b)) hq
    change C (eval b _) = C (eval b _) at he
    rw [eval_sub,eval_C,map_sub,eval_mul,map_mul] at he
    exact (K.sub_mem_iff_left (h p hp)).mp (he.symm ▸ K.mul_mem_left _ hq')

#print axioms LeastEquation.residual_eq
#print axioms eval_mem_all

end Polynomial

/-!
## Polynomial presentations of faces and principal relations

The ambient cylinder over a codimension-two integral closed subscheme is
itself too large for the bounded-cycle API. Only its *sections after cutting*
are required to be bounded below.
-/

section Faces

open Polynomial

variable (F) in
def line (Q : Ideal R) : R →ₐ[F] (R ⧸ Q)[X] :=
  CAlgHom.comp (Ideal.Quotient.mkₐ F Q)

theorem line_apply (Q : Ideal R) (x : R) :
    line F Q x = C (Ideal.Quotient.mk Q x) := rfl

theorem line_generated (Q : Ideal R) : Generated F (line F Q) X := by
  intro U hx hb p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact U.add_mem hp hq
  | monomial n a =>
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← C_mul_X_pow_eq_monomial]
    exact U.mul_mem (hb x) (U.pow_mem hx n)

theorem delta_X (c : F) : delta (X : B[X]) c = X - C (algebraMap F B c) := rfl

theorem line_end (Q : Ideal R) [Q.IsPrime] (c : F) : EndAt (line F Q) X c Q := by
  refine ⟨?_,?_,ring_onto (line_generated Q) c⟩
  · rw [delta_X]
    exact fun _ h => (mul_eq_zero.mp h).resolve_left (X_sub_C_ne_zero _)
  intro x
  rw [line_apply,delta_X,dvd_iff_isRoot,IsRoot,eval_C,Ideal.Quotient.eq_zero_iff_mem]

theorem span_regular [IsDomain B] {p : B[X]} {c : F}
    (h : p.eval (algebraMap F B c) ≠ 0) :
    RegularOn (delta X c) (Ideal.span {p}) := by
  intro y hy
  rw [Ideal.mem_span_singleton,delta_X] at hy
  obtain ⟨g,hg⟩ := hy
  let a := algebraMap F B c
  have he := congrArg (eval a) hg
  rw [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,eval_mul] at he
  obtain ⟨w,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot g a from
    (mul_eq_zero.mp he.symm).resolve_left h)
  rw [Ideal.mem_span_singleton]
  exact ⟨w,mul_left_cancel₀ (X_sub_C_ne_zero a) (hg.trans (mul_left_comm _ _ _))⟩

theorem span_face (W : CodimTwo F R) (p : (Coord W)[X]) (c : F) :
    sectionIdeal (line F W.ideal) X c (Ideal.span {p}) =
      zeroIdeal W (p.eval (algebraMap F (Coord W) c)) := by
  let a := algebraMap F (Coord W) c
  ext x
  rw [mem_zeroIdeal,sectionIdeal,Ideal.mem_comap,mem_cut_iff,delta_X]
  change (∃ z, C (Ideal.Quotient.mk W.ideal x) - (X - C a)*z ∈ Ideal.span {p}) ↔ _
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hz
    have he := congrArg (eval a) hu
    rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,sub_zero,eval_mul] at he
    exact ⟨_,he⟩
  rintro ⟨u,hu⟩
  have hd : X - C a ∣ C (Ideal.Quotient.mk W.ideal x) - p * C u := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,eval_mul,eval_C,hu,sub_self]
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,?_⟩
  rw [← hz,sub_sub_cancel,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

theorem span_joined (W : CodimTwo F R) (p : (Coord W)[X])
    (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) :
    Joined F (zeroIdeal W (p.eval 0)) (zeroIdeal W (p.eval 1)) := by
  let L := Ideal.span {p}
  let q := Ideal.Quotient.mkₐ F L
  have h (c : F) (he : p.eval (algebraMap F (Coord W) c) ≠ 0) :
      EndAt (q.comp (line F W.ideal)) (q X) c
        (zeroIdeal W (p.eval (algebraMap F (Coord W) c))) := by
    rw [← span_face]
    exact (line_end W.ideal c).subfamily (span_regular he)
  have hz := h 0 (by rw [map_zero];exact h0)
  have ho := h 1 (by rw [map_one];exact h1)
  rw [map_zero] at hz
  rw [map_one] at ho
  refine ⟨_,inferInstance,inferInstance,q.comp (line F W.ideal),q X,?_,hz,ho⟩
  intro U hx hr y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective F L y
  exact line_generated W.ideal (U.comap q) hx hr z

/-- Even a numerator and denominator with common zeros give an admissible
closed family. Its equation need not be primitive or irreducible. -/
theorem interpolate (W : CodimTwo F R) {a b : Coord W} (ha : a ≠ 0) (hb : b ≠ 0) :
    Joined F (zeroIdeal W a) (zeroIdeal W b) := by
  let p : (Coord W)[X] := C a + X * C (b-a)
  have h0 : p.eval 0 = a := by simp [p]
  have h1 : p.eval 1 = b := by simp [p]
  have h := span_joined W p (h0 ▸ ha) (h1 ▸ hb)
  rwa [h0,h1] at h

variable [Algebra.FiniteType F R]

variable (F R) in
theorem principal_le_rational : principal F R ≤ rational F R := by
  apply Submodule.span_le.mpr
  rintro z ⟨W,f,hz⟩
  obtain ⟨a,b,ha,hb,he⟩ := fraction_exists W f
  rw [hz.unique (difference_isDivisor W f ha hb he)]
  exact (interpolate W ha hb).rationally_equivalent
    (bound_of_gt W (gt_zeroIdeal W ha)) (bound_of_gt W (gt_zeroIdeal W hb))

variable {r : R →ₐ[F] A} {t : A} {c : F} {L : Ideal A} {I : Ideal R}

/-- Generalization to the case where only the cut has a dimension bound. -/
theorem cut_mass (g : Generated F r t)
    (hi : (codimThree F R).bound I) (e : sectionIdeal r t c L = I) (P : Component F R) :
    ∃ k : ℕ, mass (baseSet r P) (cut L (delta t c)) = k ∧ fundamental F I hi P = k := by
  subst I
  have hs (y : A) : ∃ x, y - r.toRingHom x ∈ cut L (delta t c) := by
    obtain ⟨x,hx⟩ := ring_onto g c y
    exact ⟨x,(show Ideal.span {delta t c} ≤ cut L (delta t c) from le_sup_right)
      (Ideal.mem_span_singleton.mpr hx)⟩
  rw [baseSet,← transfer_mass _ _ hs]
  exact measures F _ hi P

theorem leading_of_cut (g : Generated F r t) (hi : (codimThree F R).bound I)
    (e : sectionIdeal r t c L = I) (hr : RegularOn (delta t c) L) :
    Leading r t c L (fundamental F I hi) := by
  intro P
  obtain ⟨k,hk,he⟩ := cut_mass g hi e P
  rw [he]
  exact thick_regular _ hr hk

theorem leading_span (W : CodimTwo F R) (p : (Coord W)[X]) (c : F)
    (h : p.eval (algebraMap F (Coord W) c) ≠ 0) :
    Leading (line F W.ideal) X c (Ideal.span {p}) (zeros W _ h) :=
  leading_of_cut (line_generated W.ideal) (bound_of_gt W (gt_zeroIdeal W h))
    (span_face W p c) (span_regular h)

#print axioms principal_le_rational
#print axioms leading_span

end Faces

/-!
## Vertical terms make the same contribution at the two faces

For a possibly nonreduced closed subscheme of a cylinder whose projection
already has the cycle dimension bound, compare the leading cycles of
the thickened fibers. A component supported on a face contributes zero.
-/

section Vertical

open Polynomial

variable {Q : Ideal R} {L : Ideal (R ⧸ Q)[X]} {c : F}

theorem contraction_le (Q : Ideal R) (L : Ideal (R ⧸ Q)[X]) (c : F) :
    L.comap (line F Q).toRingHom ≤ sectionIdeal (line F Q) X c L :=
  Ideal.comap_mono le_sup_left

/-- A regular section equal to the contraction forces a cylinder. -/
theorem cylinder_face [Q.IsPrime] (hr : RegularOn (delta X c) L)
    (h : sectionIdeal (line F Q) X c L ≤ L.comap (line F Q).toRingHom) (d : F) :
    sectionIdeal (line F Q) X d L = L.comap (line F Q).toRingHom := by
  let a := algebraMap F (R ⧸ Q) c
  have hev (p : (R ⧸ Q)[X]) (hp : p ∈ L) : C (p.eval a) ∈ L := by
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (p.eval a)
    have he : C (p.eval a) = line F Q x := by rw [line_apply,hx]
    rw [he]
    apply (show ∀ y ∈ sectionIdeal (line F Q) X c L, line F Q y ∈ L from fun _ hy => h hy)
    change line F Q x ∈ cut L (X - C a)
    rw [← he]
    have hu : p - C (p.eval a) ∈ cut L (X - C a) :=
      (show Ideal.span {X - C a} ≤ cut L (X - C a) from le_sup_right)
        (Ideal.mem_span_singleton.mpr X_sub_C_dvd_sub_C_eval)
    exact ((cut L (X - C a)).sub_mem_iff_right
      ((show L ≤ cut L (X - C a) from le_sup_left) hp)).mp hu
  refine le_antisymm ?_ (contraction_le Q L d)
  intro x hx
  obtain ⟨g,hg⟩ := mem_cut_iff.mp (show line F Q x ∈ cut L (delta X d) from hx)
  have he := eval_mem_all (a := a) hr hev (algebraMap F (R ⧸ Q) d) _ hg
  rw [line_apply,delta_X,eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,sub_zero] at he
  exact he

variable [Algebra.FiniteType F R]

theorem supported_on_face (hb : (codimThree F R).bound (L.comap (line F Q).toRingHom))
    (hc : delta X c ∈ L) (d : F) : Leading (line F Q) X d L 0 := by
  intro P
  obtain ⟨k,hk,_⟩ := cut_mass (line_generated Q)
    (bounded F hb (contraction_le Q L c)) rfl P
  have he : cut L (delta X c) = L :=
    sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hc)
  rw [he] at hk
  rw [Finsupp.zero_apply]
  exact thick_finite _ (hk.symm ▸ ENat.natCast_ne_top k) _

theorem prime_vertical [Q.IsPrime] [L.IsPrime]
    (hb : (codimThree F R).bound (L.comap (line F Q).toRingHom))
    {a b : F} (ha : delta X a ∉ L) (hb' : delta X b ∉ L) :
    ∃ z, Leading (line F Q) X a L z ∧ Leading (line F Q) X b L z := by
  let T := L.comap (line F Q).toRingHom
  have ra := section_regular ha
  have rb := section_regular hb'
  have g := line_generated (F := F) Q
  by_cases ea : sectionIdeal (line F Q) X a L ≤ T
  · exact ⟨_,leading_of_cut g hb (cylinder_face ra ea a) ra,
      leading_of_cut g hb (cylinder_face ra ea b) rb⟩
  by_cases eb : sectionIdeal (line F Q) X b L ≤ T
  · exact ⟨_,leading_of_cut g hb (cylinder_face rb eb a) ra,
      leading_of_cut g hb (cylinder_face rb eb b) rb⟩
  have sa := lt_of_le_not_ge (contraction_le Q L a) ea
  have sb := lt_of_le_not_ge (contraction_le Q L b) eb
  have la := leading_of_cut g (bounded F hb sa.le) rfl ra
  have lb := leading_of_cut g (bounded F hb sb.le) rfl rb
  rw [fundamental_lower F _ _ (lower_of_gt hb sa)] at la
  rw [fundamental_lower F _ _ (lower_of_gt hb sb)] at lb
  exact ⟨0,la,lb⟩

/-- Slicing a vertical term at either parameter has the same leading cycle.
The proof uses additivity of thickened fibers, also for embedded components. -/
theorem vertical [Q.IsPrime] (L : Ideal (R ⧸ Q)[X])
    (hb : (codimThree F R).bound (L.comap (line F Q).toRingHom)) (a b : F) :
    ∃ z, Leading (line F Q) X a L z ∧ Leading (line F Q) X b L z := by
  let _ := Algebra.FiniteType.isNoetherianRing F ((R ⧸ Q)[X])
  induction L using WellFoundedGT.induction with
  | ind L ih =>
    by_cases ha : delta X a ∈ L
    · exact ⟨0,supported_on_face hb ha a,supported_on_face hb ha b⟩
    by_cases hc : delta X b ∈ L
    · exact ⟨0,supported_on_face hb hc a,supported_on_face hb hc b⟩
    by_cases hp : L.IsPrime
    · exact prime_vertical hb ha hc
    have ht : L ≠ ⊤ := by rintro rfl; exact ha Submodule.mem_top
    rw [Ideal.isPrime_iff,and_iff_right ht] at hp
    push Not at hp
    obtain ⟨x,y,hxy,hx,hy⟩ := hp
    have hr : L < residual L x :=
      lt_of_le_not_ge (fun z hz => L.mul_mem_left x hz) (fun h => hy (h hxy))
    have hs : L < cut L x :=
      lt_of_le_not_ge le_sup_left (fun h => hx (h (cut_mem _ _)))
    obtain ⟨z,hz,hz'⟩ := ih _ hr (bounded F hb (Ideal.comap_mono hr.le))
    obtain ⟨w,hw,hw'⟩ := ih _ hs (bounded F hb (Ideal.comap_mono hs.le))
    exact ⟨_,hz.split hw,hz'.split hw'⟩

theorem scalar_vertical (W : CodimTwo F R) (L : Ideal (Coord W)[X])
    {s : Coord W} (hs : s ≠ 0) (a b : F) :
    ∃ z, Leading (line F W.ideal) X a (cut L (C s)) z ∧
      Leading (line F W.ideal) X b (cut L (C s)) z := by
  apply vertical
  apply bounded F (bound_of_gt W (gt_zeroIdeal W hs))
  intro x hx
  obtain ⟨y,hy⟩ := (mem_zeroIdeal W s x).mp hx
  change C (Ideal.Quotient.mk W.ideal x) ∈ cut L (C s)
  rw [hy,map_mul]
  exact (cut L (C s)).mul_mem_right _ (cut_mem _ _)

#print axioms vertical
#print axioms scalar_vertical

end Vertical

/-!
## Integral affine-line families give ordinary principal divisors

The polynomial variable is measured over the coordinate ring of the closure
of the projection. In positive generic relative dimension the family is a
cylinder. Otherwise a least-degree equation gives the rational function.
-/

section Comparison

open Polynomial

def projectionInclusion (r : R →ₐ[F] A) : (R ⧸ RingHom.ker r) →ₐ[F] A :=
  Ideal.Quotient.liftₐ _ r (fun _ h => h)

theorem projection_injective (r : R →ₐ[F] A) : Function.Injective (projectionInclusion r) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact fun h => Ideal.Quotient.eq_zero_iff_mem.mpr h

def present (r : R →ₐ[F] A) (t : A) : (R ⧸ RingHom.ker r)[X] →ₐ[F] A :=
  aevalTower (projectionInclusion r) t

theorem present_C (r : R →ₐ[F] A) (t : A) (x : R ⧸ RingHom.ker r) :
    present r t (C x) = projectionInclusion r x := aevalTower_C _ _ _

theorem present_line (r : R →ₐ[F] A) (t : A) (x : R) :
    present r t (line F (RingHom.ker r) x) = r x :=
  present_C _ _ _

theorem present_delta (r : R →ₐ[F] A) (t : A) (c : F) :
    present r t (delta X c) = delta t c := by
  rw [map_delta,present,aevalTower_X]

variable {r : R →ₐ[F] A} {t : A} {c : F} {I J : Ideal R}

theorem present_surjective (g : Generated F r t) : Function.Surjective (present r t) :=
  g (present r t).range ⟨X,aevalTower_X _ _⟩ (fun x => ⟨_,present_line _ _ x⟩)

theorem ker_no_constant (r : R →ₐ[F] A) (t : A) (x : R ⧸ RingHom.ker r) (hx : x ≠ 0) :
    C x ∉ RingHom.ker (present r t) := by
  rw [RingHom.mem_ker,present_C]
  exact (map_ne_zero_iff _ (projection_injective r)).mpr hx

theorem present_face (g : Generated F r t) (e : EndAt r t c I) :
    sectionIdeal (line F (RingHom.ker r)) X c (RingHom.ker (present r t)) = I := by
  ext x
  rw [sectionIdeal,Ideal.mem_comap,mem_cut_iff,e.ker]
  constructor
  · rintro ⟨y,hy⟩
    rw [RingHom.mem_ker,map_sub,map_mul,present_delta,sub_eq_zero] at hy
    exact ⟨_,(present_line r t x).symm.trans hy⟩
  rintro ⟨y,hy⟩
  obtain ⟨p,rfl⟩ := present_surjective g y
  refine ⟨p,?_⟩
  rw [RingHom.mem_ker,map_sub,map_mul,present_delta,sub_eq_zero]
  exact (present_line r t x).trans hy

theorem present_regular [Nontrivial A] (e : EndAt r t c I) :
    delta X c ∉ RingHom.ker (present r t) := by
  rw [RingHom.mem_ker,present_delta]
  exact fun h => one_ne_zero (e.regular 1 (by rw [h,zero_mul]))

variable [Algebra.FiniteType F R]

theorem projection_dim [IsDomain A] (g : Generated F r t)
    (h : RingHom.ker (present r t) ≠ ⊥) :
    trdeg F (R ⧸ RingHom.ker r) = trdeg F A := by
  let _ := finite_generated g
  let _ := RingHom.ker_isPrime r
  have hn : ¬ Function.Injective (present r t) :=
    fun hi => h ((RingHom.injective_iff_ker_eq_bot _).mp hi)
  have hd := dimension_drop _ (present_surjective g) hn
  rw [← trdeg_add_eq F (R ⧸ RingHom.ker r) (A := (R ⧸ RingHom.ker r)[X]),
    Polynomial.trdeg_of_isDomain] at hd
  refine le_antisymm (trdeg_le_of_injective _ (projection_injective r)) ?_
  obtain ⟨n,hn⟩ := lt_aleph0.mp
    (show trdeg F (R ⧸ RingHom.ker r) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
  rw [hn] at hd ⊢
  exact Cardinal.lt_natCast_add_one_iff.mp hd

/-- The extraneous terms add the *same* cycle to the two sections. -/
theorem common_correction (W : CodimTwo F R) {K : Ideal (Coord W)[X]} [K.IsPrime]
    {p : (Coord W)[X]} (hp : LeastEquation K p)
    (hc : ∀ u : Coord W, u ≠ 0 → C u ∉ K)
    {a b : F} (ha : p.eval (algebraMap F (Coord W) a) ≠ 0)
    (hb : p.eval (algebraMap F (Coord W) b) ≠ 0)
    {z w : IntegralCycles F R} (hz : Leading (line F W.ideal) X a K z)
    (hw : Leading (line F W.ideal) X b K w) :
    ∃ v, zeros W _ ha = z + v ∧ zeros W _ hb = w + v := by
  let _ := Algebra.FiniteType.isNoetherianRing F ((Coord W)[X])
  obtain ⟨s,hs,he⟩ := hp.residual_eq hc
  obtain ⟨v,hva,hvb⟩ := scalar_vertical W (Ideal.span {p}) hs a b
  rw [← he] at hz hw
  exact ⟨v,(leading_span W p a ha).unique (hz.split hva),
    (leading_span W p b hb).unique (hw.split hvb)⟩

/-- Unless the two ideals already agree, the difference of the proper faces is
one divisor on the closure of the projection. The rational function is the
ratio of the values of the same least-degree equation at the two faces. -/
theorem family_divisor [IsDomain A] (g : Generated F r t)
    (hd : trdeg F A + 2 = trdeg F R) (e : EndAt r t 0 I) (e' : EndAt r t 1 J)
    (hi : (codimThree F R).bound I) (hj : (codimThree F R).bound J) :
    I = J ∨ ∃ (W : CodimTwo F R) (f : (FunctionField W)ˣ),
      W.ideal = RingHom.ker r ∧ IsDivisor W f (fundamental F I hi - fundamental F J hj) := by
  let _ := RingHom.ker_isPrime r
  let K := RingHom.ker (present r t)
  let _ : K.IsPrime := RingHom.ker_isPrime _
  have h0 := present_face g e
  have h1 := present_face g e'
  by_cases hk : K = ⊥
  · left
    rw [show RingHom.ker (present r t) = ⊥ from hk,(line_end (RingHom.ker r) (0 : F)).section_bot] at h0
    rw [show RingHom.ker (present r t) = ⊥ from hk,(line_end (RingHom.ker r) (1 : F)).section_bot] at h1
    exact h0.symm.trans h1
  right
  let W : CodimTwo F R := ⟨RingHom.ker r,inferInstance,by rw [projection_dim g hk,hd]⟩
  obtain ⟨p,hp⟩ := leastEquation_exists hk
  have ha : p.eval (algebraMap F (Coord W) 0) ≠ 0 := hp.eval_ne (present_regular e)
  have hb : p.eval (algebraMap F (Coord W) 1) ≠ 0 := hp.eval_ne (present_regular e')
  have hz := leading_of_cut (line_generated (RingHom.ker r)) hi h0 (section_regular (present_regular e))
  have hw := leading_of_cut (line_generated (RingHom.ker r)) hj h1 (section_regular (present_regular e'))
  obtain ⟨v,hv,hv'⟩ := common_correction W hp (ker_no_constant r t) ha hb hz hw
  have he := difference_isDivisor W (ratio W ha hb) ha hb rfl
  rw [hv,hv',add_sub_add_right_eq_sub] at he
  exact ⟨W,_,rfl,he⟩

theorem proper_difference (h : ProperFamily F I J)
    (hi : (codimThree F R).bound I) (hj : (codimThree F R).bound J) :
    I = J ∨ ∃ (W : CodimTwo F R) (f : (FunctionField W)ˣ),
      IsDivisor W f (fundamental F I hi - fundamental F J hj) := by
  obtain ⟨A,_,_,_,r,t,g,hd,e,e'⟩ := h
  rcases family_divisor g hd e e' hi hj with h | ⟨W,f,_,hf⟩
  · exact Or.inl h
  exact Or.inr ⟨W,f,hf⟩

variable (F R)

theorem rational_le_principal : rational F R ≤ principal F R := by
  rw [rational_eq_proper]
  apply Submodule.span_le.mpr
  rintro z ⟨I,J,hi,hj,h,rfl⟩
  rcases proper_difference h hi hj with rfl|hd
  · rw [sub_self]
    exact Submodule.zero_mem _
  exact Submodule.subset_span hd

/-- Equality in the original integral-cycle module, before any quotient. -/
theorem rational_eq_principal : rational F R = principal F R :=
  le_antisymm (rational_le_principal F R) (principal_le_rational F R)

#print axioms family_divisor
#print axioms proper_difference
#print axioms rational_eq_principal

end Comparison

#print IsDivisor
#print principal
#check @IsDivisor.order_at
#check @family_divisor
#check @rational_eq_principal

/-!
## Finite sums in the ordinary presentation

One rational function per source suffices. This removes the integer span
from the membership criterion, including repeated and negative terms.
-/

section FiniteSums

variable [Algebra.FiniteType F R]

theorem divisor_one (W : CodimTwo F R) : divisor W 1 = 0 := by
  rw [divisor_eq W 1 (a := 1) (b := 1) one_ne_zero one_ne_zero
    (by rw [map_one,div_one]; rfl),sub_self]

theorem divisor_mul (W : CodimTwo F R) (f g : (FunctionField W)ˣ) :
    divisor W (f * g) = divisor W f + divisor W g := by
  obtain ⟨a,b,ha,hb,hf⟩ := fraction_exists W f
  obtain ⟨c,d,hc,hd,hg⟩ := fraction_exists W g
  have h : frac W (a * c) / frac W (b * d) = (f * g).val := by
    rw [map_mul,map_mul,← div_mul_div_comm,hf,hg]
    rfl
  rw [divisor_eq W _ (mul_ne_zero ha hc) (mul_ne_zero hb hd) h,zeros_mul,zeros_mul,
    divisor_eq W f ha hb hf,divisor_eq W g hc hd hg,add_sub_add_comm]

def divisorHom (W : CodimTwo F R) : Additive (FunctionField W)ˣ →+ IntegralCycles F R where
  toFun f := divisor W f.toMul
  map_zero' := divisor_one W
  map_add' f g := divisor_mul W f.toMul g.toMul

theorem divisor_zpow (W : CodimTwo F R) (f : (FunctionField W)ˣ) (m : ℤ) :
    divisor W (f ^ m) = m • divisor W f :=
  map_zsmul (divisorHom W) m (Additive.ofMul f)

theorem rational_iff_sum (z : IntegralCycles F R) :
    z ∈ rational F R ↔
    ∃ (s : Finset (CodimTwo F R)) (f : ∀ W : CodimTwo F R, (FunctionField W)ˣ),
      (∀ W, W ∉ s → f W = 1) ∧ z = ∑ W ∈ s, divisor W (f W) := by
  rw [rational_eq_principal]
  constructor
  · intro hz
    unfold principal at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨W,f,h⟩ := hz
      let g : ∀ V : CodimTwo F R, (FunctionField V)ˣ := fun _ => 1
      refine ⟨{W},Function.update g W f,?_,?_⟩
      · intro V hv
        rw [Finset.mem_singleton] at hv
        exact Function.update_of_ne hv f g
      rw [Finset.sum_singleton,Function.update_self]
      exact h.unique (divisor_spec W f)
    | zero => exact ⟨∅,fun _ => 1,fun _ _ => rfl,Finset.sum_empty.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨s,f,hf,ex⟩ := hx
      obtain ⟨t,g,hg,ey⟩ := hy
      refine ⟨s ∪ t,fun W => f W * g W,?_,?_⟩
      · intro W hw
        change f W * g W = 1
        rw [hf W (fun h => hw (Finset.mem_union_left _ h)),
          hg W (fun h => hw (Finset.mem_union_right _ h)),one_mul]
      rw [ex,ey]
      simp only [divisor_mul,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·)
        (Finset.sum_subset Finset.subset_union_left (fun W _ h => by rw [hf W h,divisor_one]))
        (Finset.sum_subset Finset.subset_union_right (fun W _ h => by rw [hg W h,divisor_one]))
    | smul m z _ h =>
      obtain ⟨s,f,hf,ez⟩ := h
      refine ⟨s,fun W => f W ^ m,fun W hw => by simp only [hf W hw,one_zpow],?_⟩
      rw [ez,Finset.smul_sum]
      exact Finset.sum_congr rfl fun W _ => (divisor_zpow W _ _).symm
  rintro ⟨s,f,_,rfl⟩
  exact Submodule.sum_mem _ fun W _ => divisor_mem W (f W)

#print axioms divisor_mul
#print axioms divisor_zpow
#print axioms rational_iff_sum
#check @rational_iff_sum

end FiniteSums

end
end PhaseTwo.ManuscriptChow.AffineDivisor

namespace PhaseTwo.ManuscriptChow.GraphPullback
noncomputable section
open Algebra Cardinal
open scoped Classical Polynomial ENat
set_option autoImplicit false

variable {F R B A : Type} [Field F] [CommRing R] [CommRing B] [CommRing A]
  [Algebra F R] [Algebra F B] [Algebra F A]

/-!
## Normal cones under a closed base change

For ideals J,L in A, the natural closed immersion of the J(A/L)-cone
into the restriction to A/(J+L) of the J-cone is an isomorphism precisely
when every J-power intersects L in the product (Noetherian converse).
-/

section Cone

open CharTwo CharTwo.Symbol PhaseTwo.Orbit

/-- Equations in the ambient ring of the normal cone that cut out
the restriction of that cone to the intersection. -/
def restriction (J L : Ideal A) : Ideal (Gr (adic J)) := L.map (grBase (adic J))

variable (F) in
/-- The canonical map to the normal cone after imposing L. -/
def coneMap (J L : Ideal A) :=
  gradedQuot (Ideal.Quotient.mkₐ F L) J

variable (F) in
/-- Equality of the two closed cones in the ambient normal cone, as schemes. -/
def FullCone (J L : Ideal A) : Prop :=
  RingHom.ker (coneMap F J L) = restriction J L

def PowerIntersection (J L : Ideal A) : Prop :=
  ∀ n : ℕ, J^n ⊓ L = J^n * L

variable {J L : Ideal A} {n : ℕ} {x : A}

theorem PowerIntersection.first (h : PowerIntersection J L) : J ⊓ L = J * L := by
  simpa only [pow_one] using h 1

theorem term_of_product (h : x ∈ J^n * L) :
    ∃ hx : x ∈ adic J n, term (adic J) n x hx ∈ restriction J L := by
  refine Submodule.mul_induction_on (M := J^n) (N := L) h ?_ ?_
  · intro a ha b hb
    refine ⟨Ideal.mul_le_left (Ideal.mul_mem_mul ha hb),?_⟩
    have he := (restriction J L).mul_mem_left (term (adic J) n a ha)
      (show term (adic J) 0 b (mem_zero _ _) ∈ restriction J L from
        Ideal.mem_map_of_mem (grBase (adic J)) hb)
    rw [term_mul] at he
    exact he
  · intro a b ha hb
    obtain ⟨ha,he⟩ := ha
    obtain ⟨hb,hf⟩ := hb
    refine ⟨(adic J n).add_mem ha hb,?_⟩
    rw [← term_add _ ha hb]
    exact Ideal.add_mem _ he hf

theorem proj_times_base (J : Ideal A) (n : ℕ) (u : Gr (adic J)) (x : A) :
    proj (adic J) n (u * grBase (adic J) x) = proj (adic J) n u * grBase (adic J) x := by
  induction u using gr_induction _ with
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul]
  | hom q a ha =>
    change proj _ _ (_ * term _ 0 x (mem_zero _ _)) = _
    rw [term_mul,proj_term,proj_term]
    by_cases e : n = q
    · rw [ite_eq_left (show n = q + 0 from e),ite_eq_left e]
      exact (term_mul _ ha (mem_zero _ x)).symm
    · rw [ite_eq_right (show n ≠ q + 0 from e),ite_eq_right e,zero_mul]

theorem restriction_proj (n : ℕ) {u : Gr (adic J)} (h : u ∈ restriction J L) :
    ∃ (x : A) (_ : x ∈ J^n * L) (hx : x ∈ adic J n), proj (adic J) n u = term (adic J) n x hx := by
  suffices hh : ∀ w : Gr (adic J),
      ∃ (x : A) (_ : x ∈ J^n * L) (hx : x ∈ adic J n),
        proj (adic J) n (w*u) = term (adic J) n x hx by
    simpa only [one_mul] using hh 1
  change u ∈ Submodule.span (Gr (adic J)) ((grBase (adic J)) '' (L : Set A)) at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b,hb,rfl⟩ := hy
    intro w
    obtain ⟨a,ha,he⟩ := (mem_homogeneous (adic J) (q := n)
      (x := proj (adic J) n w)).mp ⟨w,rfl⟩
    have hx := Ideal.mul_mem_mul (show a ∈ J^n from ha) hb
    refine ⟨a*b,hx,Ideal.mul_le_left hx,?_⟩
    rw [proj_times_base,← he]
    exact term_mul _ ha (mem_zero _ b)
  | zero =>
    intro w
    exact ⟨0,Ideal.zero_mem _,Ideal.zero_mem _,by rw [mul_zero,map_zero,term_zero]⟩
  | add x y _ _ hx hy =>
    intro w
    obtain ⟨a,ha,ha',he⟩ := hx w
    obtain ⟨b,hb,hb',hf⟩ := hy w
    refine ⟨a+b,Ideal.add_mem _ ha hb,Ideal.add_mem _ ha' hb',?_⟩
    rw [mul_add,map_add,he,hf,term_add]
  | smul a x _ hx =>
    intro w
    rw [smul_eq_mul,← mul_assoc]
    exact hx _

variable (F) in
theorem restriction_le (J L : Ideal A) : restriction J L ≤ RingHom.ker (coneMap F J L) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change coneMap F J L (term (adic J) 0 a (mem_zero _ _)) = 0
  rw [coneMap,gradedQuot_term,term_eq_zero_iff]
  have hz : Ideal.Quotient.mkₐ F L a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  rw [hz]
  exact Ideal.zero_mem _

variable (F) in
theorem cone_proj (J L : Ideal A) (n : ℕ) (u : Gr (adic J)) :
    coneMap F J L (proj (adic J) n u) =
      proj (adic (J.map (Ideal.Quotient.mkₐ F L).toRingHom)) n (coneMap F J L u) := by
  induction u using gr_induction _ with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | hom q a ha =>
    rw [coneMap,gradedQuot_term,proj_term,proj_term]
    split
    · exact gradedQuot_term _ _ ha
    · exact map_zero _

/-- Every homogeneous component of the cone kernel has a representative
that lies in the actual ideal of the closed subscheme. -/
theorem lift_initial {n : ℕ} {a : A} (ha : a ∈ adic J n)
    (h : term (adic J) n a ha ∈ RingHom.ker (coneMap F J L)) :
    ∃ (b : A) (hb : b ∈ adic J n), b ∈ L ∧
      term (adic J) n b hb = term (adic J) n a ha := by
  rw [RingHom.mem_ker,coneMap,gradedQuot_term,term_eq_zero_iff] at h
  let k := (Ideal.Quotient.mkₐ F L).toRingHom
  have hm : k a ∈ (J^(n+1)).map k := by rw [Ideal.map_pow];exact h
  obtain ⟨d,hd,he⟩ := (Ideal.mem_map_iff_of_surjective k Ideal.Quotient.mk_surjective).mp hm
  refine ⟨a-d,(J^n).sub_mem ha (Ideal.pow_le_pow_right (Nat.le_succ n) hd),?_,?_⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change k _ = 0
    rw [map_sub,he,sub_self]
  symm
  apply (term_eq_iff _ _ _).mpr
  rw [sub_sub_cancel]
  exact hd

theorem cone_induction {P : Gr (adic J) → Prop} {u : Gr (adic J)}
    (hu : u ∈ RingHom.ker (coneMap F J L))
    (hz : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (ht : ∀ n a (h : a ∈ adic J n), a ∈ L → P (term (adic J) n a h)) : P u := by
  obtain ⟨p,rfl⟩ := grMk_surjective _ u
  rw [← sum_term]
  refine Finset.sum_induction _ P ha hz ?_
  intro n _
  have hk := cone_proj F J L n (grMk (adic J) p)
  rw [RingHom.mem_ker.mp hu,map_zero,proj_grMk] at hk
  obtain ⟨b,hb,hl,he⟩ := lift_initial (coeff_mem _ p n) (RingHom.mem_ker.mpr hk)
  rw [← he]
  exact ht _ _ hb hl

variable (F) in
theorem PowerIntersection.fullCone (h : PowerIntersection J L) : FullCone F J L := by
  refine le_antisymm ?_ (restriction_le F _ _)
  intro u hu
  refine cone_induction (P := fun v => v ∈ restriction J L) hu
    (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _) ?_
  intro n a ha hl
  obtain ⟨_,ht⟩ := term_of_product ((h n).le (show a ∈ J^n ⊓ L from ⟨ha,hl⟩))
  exact ht

theorem FullCone.improve (h : FullCone F J L) (n : ℕ) :
    J^n ⊓ L ≤ J^n * L ⊔ (J^(n+1) ⊓ L) := by
  intro x hx
  have ht : term (adic J) n x hx.1 ∈ restriction J L := by
    rw [← show RingHom.ker (coneMap F J L) = restriction J L from h,
      RingHom.mem_ker,coneMap,gradedQuot_term,term_eq_zero_iff]
    have hz : Ideal.Quotient.mkₐ F L x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx.2
    rw [hz]
    exact Ideal.zero_mem _
  obtain ⟨y,hy,hy',he⟩ := restriction_proj n ht
  rw [proj_term,ite_eq_left rfl,term_eq_iff] at he
  exact Submodule.mem_sup.mpr
    ⟨y,hy,x-y,⟨he,L.sub_mem hx.2 (Ideal.mul_le_right hy)⟩,add_sub_cancel _ _⟩

theorem FullCone.iterate (h : FullCone F J L) (n k : ℕ) :
    J^n ⊓ L ≤ J^n * L ⊔ (J^(n+k) ⊓ L) := by
  induction k with
  | zero => exact le_sup_right
  | succ k ih =>
    refine ih.trans (sup_le le_sup_left ((h.improve (n+k)).trans ?_))
    exact sup_le ((Ideal.mul_mono (Ideal.pow_le_pow_right (Nat.le_add_right _ _)) le_rfl).trans
      le_sup_left) le_sup_right

theorem FullCone.powers [IsNoetherianRing A] (h : FullCone F J L) : PowerIntersection J L := by
  obtain ⟨k,har⟩ := artin_rees_ideals J L
  intro n
  have hk := har (n+k)
  rw [Nat.add_sub_cancel] at hk
  exact le_antisymm ((h.iterate n k).trans (sup_le le_rfl hk)) Ideal.mul_le_inf

theorem fullCone_iff [IsNoetherianRing A] (J L : Ideal A) :
    FullCone F J L ↔ PowerIntersection J L :=
  ⟨FullCone.powers,PowerIntersection.fullCone F⟩

variable (F) in
/-- The canonical homomorphism, after restricting the ambient cone. -/
def restrictedMap (J L : Ideal A) :=
  Ideal.Quotient.liftₐ (restriction J L) (coneMap F J L)
    (fun _ hx => restriction_le F J L hx)

theorem restrictedMap_mk (x : Gr (adic J)) :
    restrictedMap F J L (Ideal.Quotient.mk (restriction J L) x) = coneMap F J L x := rfl

variable (F) in
theorem restrictedMap_surjective (J L : Ideal A) : Function.Surjective (restrictedMap F J L) := by
  intro y
  obtain ⟨x,rfl⟩ := gradedQuot_surj J (Ideal.Quotient.mkₐ_surjective F L) y
  exact ⟨Ideal.Quotient.mk _ x,rfl⟩

theorem fullCone_iff_bijective (J L : Ideal A) :
    FullCone F J L ↔ Function.Bijective (restrictedMap F J L) := by
  constructor
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,restrictedMap_surjective F J L⟩
    intro x hx
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← show RingHom.ker (coneMap F J L) = restriction J L from h]
    exact hx
  intro h
  refine le_antisymm ?_ (restriction_le F J L)
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply h.1
  rw [map_zero]
  exact hx

#print axioms fullCone_iff
#print axioms fullCone_iff_bijective

end Cone

/-!
## General translates satisfy the graph normal-cone condition

The same open set works for every infinitesimal neighborhood of the graph.
The ideals and cones used here belong to the product of the two given schemes.
-/

section Incidence

open CharTwo.OrbitOpen Algebra.TensorProduct
open scoped TensorProduct

variable {D : Type} [CommRing D] [Algebra F D]

/-- Pullback of functions to the graph. -/
def graphMap (f : R →ₐ[F] D) : R ⊗[F] D →ₐ[F] D :=
  Algebra.TensorProduct.lift f (AlgHom.id F D) (fun _ _ => Commute.all _ _)

def graphIdeal (f : R →ₐ[F] D) : Ideal (R ⊗[F] D) := RingHom.ker (graphMap f)

variable (F D) in
/-- The ideal of V(I) × Spec D. -/
def productIdeal (I : Ideal R) : Ideal (R ⊗[F] D) :=
  I.map (includeLeft : R →ₐ[F] R ⊗[F] D)

theorem graph_left (f : R →ₐ[F] D) : (graphMap f).comp includeLeft = f := by
  ext x
  change graphMap f (x ⊗ₜ[F] 1) = f x
  rw [graphMap,lift_tmul,map_one,mul_one]

theorem graph_right (f : R →ₐ[F] D) : (graphMap f).comp includeRight = AlgHom.id F D := by
  ext x
  change graphMap f (1 ⊗ₜ[F] x) = x
  rw [graphMap,lift_tmul,map_one,one_mul,AlgHom.id_apply]

theorem graph_image (f : R →ₐ[F] D) (I : Ideal R) :
    (productIdeal F D I).map (graphMap f) = I.map f := by
  rw [productIdeal,Ideal.map_mapₐ,graph_left]

theorem graph_surjective (f : R →ₐ[F] D) : Function.Surjective (graphMap f) :=
  fun d => ⟨includeRight d,DFunLike.congr_fun (graph_right f) d⟩

/-- Test only the first infinitesimal obstruction, in coordinates
the vanishing of Tor₁ for the two closed subschemes. -/
def FirstIntersection (f : R →ₐ[F] D) (I : Ideal R) : Prop :=
  graphIdeal f ⊓ productIdeal F D I = graphIdeal f * productIdeal F D I

def GraphCone (f : R →ₐ[F] D) (I : Ideal R) : Prop :=
  FullCone F (graphIdeal f) (productIdeal F D I)

theorem GraphCone.first [Algebra.FiniteType F R] [Algebra.FiniteType F D]
    {f : R →ₐ[F] D} {I : Ideal R} (h : GraphCone f I) : FirstIntersection f I := by
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  let _ := Algebra.FiniteType.isNoetherianRing F (R ⊗[F] D)
  exact (FullCone.powers h).first

/-- Remove the power of the generic denominator while retaining the full
power of the ideal of the fiber. -/
theorem intersection_powers {i : R →ₐ[F] A} {q : A →ₐ[F] B} {s : R}
    {z : R →ₐ[F] F} (hq : Function.Surjective q) (h : BasicOn (q.comp i) s) (hz : z s ≠ 0) :
    PowerIntersection (fiberIdeal i z) (RingHom.ker q) := by
  let u := i s - algebraMap F A (z s)
  have hu : u ∈ fiberIdeal i z := scalar_diff i z s
  have hc : IsCoprime (i s) u := by
    let v := algebraMap F A (z s)⁻¹
    refine ⟨v,-v,?_⟩
    rw [neg_mul,← sub_eq_add_neg,← mul_sub,show i s - u = algebraMap F A (z s) from
      sub_sub_cancel _ _,show v = algebraMap F A (z s)⁻¹ from rfl,← map_mul,inv_mul_cancel₀ hz,map_one]
  intro n
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro x hx
  have hmap : Ideal.map i (RingHom.ker z ^ n) = fiberIdeal i z ^ n := Ideal.map_pow _ _ _
  obtain ⟨m,hm⟩ := intersection hq h (RingHom.ker z ^ n)
    (x := x) (hmap.symm ▸ hx.1) hx.2
  rw [hmap,map_pow] at hm
  obtain ⟨a,b,he⟩ := hc.pow (m := m) (n := n)
  have he' := congrArg (· * x) he
  rw [add_mul,mul_assoc,mul_assoc b,one_mul] at he'
  exact he' ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ a hm)
    (Ideal.mul_mem_left _ b (Ideal.mul_mem_mul (Ideal.pow_mem_pow hu n) hx.2))

variable [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]

/-- No smoothness, separability, or transversality of geometric points is needed. -/
theorem generic_powers (m : Motion F R D) (I : Ideal R) :
    ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 →
      PowerIntersection (graphIdeal (m.translated z)) (productIdeal F D I) := by
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  let i := m.projection (AlgHom.id F R)
  let q := Ideal.Quotient.mkₐ F (productIdeal F D I)
  obtain ⟨s,hs,h⟩ := generic_basis (q.comp i)
  refine ⟨s,hs,fun z hz => ?_⟩
  have hq : RingHom.ker q = productIdeal F D I := Ideal.Quotient.mkₐ_ker F _
  have he : graphIdeal (m.translated z) = fiberIdeal i z := m.eval_ker z
  rw [he,← hq]
  exact intersection_powers (Ideal.Quotient.mkₐ_surjective F _) h hz

theorem generic_graph_cone (m : Motion F R D) (I : Ideal R) :
    ∃ s : R, s ≠ 0 ∧ ∀ z : R →ₐ[F] F, z s ≠ 0 → GraphCone (m.translated z) I := by
  obtain ⟨s,hs,h⟩ := generic_powers m I
  exact ⟨s,hs,fun z hz => (h z hz).fullCone F⟩

#print axioms generic_powers
#print axioms generic_graph_cone
#print axioms GraphCone.first

end Incidence

/-!
## Specialization of inverse images along a path with good endpoints

No genericity along the path is assumed. The first intersection condition
at a single endpoint implies regularity of its parameter on the pullback
of the closed subscheme. The proof retains the scheme structure.
-/

section GraphPath

open Polynomial Algebra.TensorProduct PhaseTwo.Parity
open scoped TensorProduct

variable {D : Type} [CommRing D] [Algebra F D]

theorem evaluate_apply (a : B) (p : B[X]) : evaluate F a p = p.eval a := by
  change aeval a p = _
  rw [coe_aeval_eq_eval]

/-- Split off a constant representative modulo the parameter, without
losing membership in the original ideal. -/
theorem reduce_at (q : A →ₐ[F] B[X]) (hq : ∀ b, ∃ x, q x = C b)
    (L : Ideal A) (a : B) (p : B[X]) (hp : p ∈ L.map q) :
    ∃ x ∈ L, ∃ y ∈ L.map q, p = q x + (X - C a)*y := by
  change p ∈ Submodule.span B[X] (q '' (L : Set A)) at hp
  induction hp using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x,hx,0,Ideal.zero_mem _,by rw [mul_zero,add_zero]⟩
  | zero => exact ⟨0,L.zero_mem,0,Ideal.zero_mem _,by rw [map_zero,mul_zero,add_zero]⟩
  | add p r _ _ hp hr =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hp
    obtain ⟨w,hw,z,hz,rfl⟩ := hr
    exact ⟨x+w,L.add_mem hx hw,y+z,Ideal.add_mem _ hy hz,by rw [map_add,mul_add,add_add_add_comm]⟩
  | smul r p _ hp =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hp
    obtain ⟨u,hu⟩ := hq (r.eval a)
    obtain ⟨w,hw⟩ := (show X - C a ∣ r - C (r.eval a) from X_sub_C_dvd_sub_C_eval)
    have he : r = q u + (X - C a)*w := by rw [hu,← hw,add_sub_cancel]
    refine ⟨u*x,L.mul_mem_left _ hx,w*q x + r*y,Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hx)) (Ideal.mul_mem_left _ _ hy),?_⟩
    rw [smul_eq_mul,mul_add,map_mul,mul_add,mul_left_comm r (X - C a),← add_assoc,
      ← mul_assoc (X - C a) w,← add_mul,← he]

theorem parameter_regular [IsDomain B] (q : A →ₐ[F] B[X]) (hq : ∀ b, ∃ x, q x = C b)
    (L : Ideal A) (a : B) (f : A →ₐ[F] B) (he : (evaluate F a).comp q = f)
    (h : RingHom.ker f ⊓ L = RingHom.ker f * L) :
    RegularOn (X - C a) (L.map q) := by
  have hv (x : A) : (q x).eval a = f x :=
    (evaluate_apply a (q x) (F := F)).symm.trans (DFunLike.congr_fun he x)
  have hd (u : A) (hu : u ∈ RingHom.ker f * L) :
      ∃ w ∈ L.map q, q u = (X - C a)*w := by
    refine Submodule.mul_induction_on (M := RingHom.ker f) (N := L) hu ?_ ?_
    · intro x hx y hy
      have hx' : IsRoot (q x) a := (hv x).trans hx
      obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hx'
      exact ⟨p*q y,Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hy),
        by rw [map_mul,hp,mul_assoc]⟩
    intro x y hx hy
    obtain ⟨v,hm,hv⟩ := hx
    obtain ⟨w,hn,hw⟩ := hy
    exact ⟨v+w,Ideal.add_mem _ hm hn,by rw [map_add,hv,hw,mul_add]⟩
  intro y hy
  obtain ⟨x,hx,w,hw,heq⟩ := reduce_at q hq L a _ hy
  have hx' : f x = 0 := by
    have hf := congrArg (eval a) heq
    rw [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,eval_add,eval_mul,eval_sub,
      eval_X,eval_C,sub_self,zero_mul,add_zero,hv] at hf
    exact hf.symm
  obtain ⟨z,hz,he'⟩ := hd x (h ▸ (show x ∈ RingHom.ker f ⊓ L from ⟨hx',hx⟩))
  rw [he',← mul_add] at heq
  exact (mul_left_cancel₀ (X_sub_C_ne_zero a) heq).symm ▸ Ideal.add_mem _ hz hw

/-- Polynomial graph over the whole path, without specializing X. -/
def pathGraph (u : R →ₐ[F] D[X]) : R ⊗[F] D →ₐ[F] D[X] :=
  Algebra.TensorProduct.lift u CAlgHom (fun _ _ => Commute.all _ _)

theorem pathGraph_right (u : R →ₐ[F] D[X]) (d : D) :
    pathGraph u (1 ⊗ₜ[F] d) = C d := by
  rw [pathGraph,lift_tmul,map_one,one_mul]
  rfl

theorem eval_pathGraph (u : R →ₐ[F] D[X]) (a : D) :
    (evaluate F a).comp (pathGraph u) = graphMap ((evaluate F a).comp u) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    change evaluate F a (pathGraph u (x ⊗ₜ[F] 1)) = graphMap _ (x ⊗ₜ[F] 1)
    rw [pathGraph,lift_tmul,map_one,mul_one,graphMap,lift_tmul,map_one,mul_one]
    rfl
  change ((evaluate F a).comp (pathGraph u)).comp includeRight =
    (graphMap ((evaluate F a).comp u)).comp includeRight
  rw [graph_right]
  apply AlgHom.ext
  intro d
  change evaluate F a (pathGraph u (1 ⊗ₜ[F] d)) = d
  rw [pathGraph_right,evaluate_apply,eval_C]

theorem cylinder_generated : Generated F (CAlgHom : D →ₐ[F] D[X]) X := by
  intro U hx hd p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact U.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact U.mul_mem (hd a) (U.pow_mem hx n)

theorem cylinder_end [IsDomain D] (c : F) :
    EndAt (CAlgHom : D →ₐ[F] D[X]) X c ⊥ := by
  refine ⟨fun _ h => (mul_eq_zero.mp h).resolve_left (X_sub_C_ne_zero _),?_,
    ring_onto cylinder_generated c⟩
  intro x
  change x ∈ (⊥ : Ideal D) ↔ X - C (algebraMap F D c) ∣ C x
  rw [dvd_iff_isRoot,IsRoot,eval_C,Ideal.mem_bot]

theorem cylinder_section (L : Ideal D[X]) (c : F) :
    sectionIdeal CAlgHom X c L = L.map (evaluate F (algebraMap F D c)) := by
  let a := algebraMap F D c
  have hs : Function.Surjective (evaluate F a) := fun x => ⟨C x,aeval_C _ x⟩
  ext x
  rw [sectionIdeal,Ideal.mem_comap,mem_cut_iff,Ideal.mem_map_iff_of_surjective _ hs]
  change (∃ p, C x - (X - C a) * p ∈ L) ↔ _
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,hp,by rw [evaluate_apply,eval_sub,eval_C,eval_mul,eval_sub,eval_X,
      eval_C,sub_self,zero_mul,sub_zero]⟩
  rintro ⟨p,hp,he⟩
  rw [evaluate_apply] at he
  have hd : X - C a ∣ C x - p := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_C,he,sub_self]
  obtain ⟨q,hq⟩ := hd
  exact ⟨q,by rw [← hq,sub_sub_cancel];exact hp⟩

theorem parameter_joined [IsDomain D] (u : A →ₐ[F] D[X]) (hu : ∀ d, ∃ x, u x = C d)
    (I : Ideal A) (f g : A →ₐ[F] D)
    (hf : (evaluate F (0 : D)).comp u = f) (hg : (evaluate F (1 : D)).comp u = g)
    (h0 : RingHom.ker f ⊓ I = RingHom.ker f * I)
    (h1 : RingHom.ker g ⊓ I = RingHom.ker g * I) :
    Joined F (I.map f) (I.map g) := by
  let L := I.map u
  let q := Ideal.Quotient.mkₐ F L
  have he (c : F) (p : A →ₐ[F] D) (ep : (evaluate F (algebraMap F D c)).comp u = p)
      (hp : RingHom.ker p ⊓ I = RingHom.ker p * I) :
      EndAt (q.comp CAlgHom) (q X) c (I.map p) := by
    rw [← ep,← Ideal.map_mapₐ,← cylinder_section]
    exact (cylinder_end c).subfamily (parameter_regular u hu I _ p ep hp)
  refine ⟨_,inferInstance,inferInstance,q.comp CAlgHom,q X,?_,
    he 0 f (by rw [map_zero]; exact hf) h0,he 1 g (by rw [map_one]; exact hg) h1⟩
  intro U hx hr y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F L y
  exact cylinder_generated (U.comap q) hx hr p

theorem path_joined [IsDomain D] (u : R →ₐ[F] D[X]) (I : Ideal R)
    (h0 : FirstIntersection ((evaluate F (0 : D)).comp u) I)
    (h1 : FirstIntersection ((evaluate F (1 : D)).comp u) I) :
    Joined F (I.map ((evaluate F (0 : D)).comp u)) (I.map ((evaluate F (1 : D)).comp u)) := by
  rw [← graph_image _ I,← graph_image _ I]
  exact parameter_joined (pathGraph u) (fun d => ⟨_,pathGraph_right u d⟩)
    (productIdeal F D I) _ _ (eval_pathGraph u _) (eval_pathGraph u _) h0 h1

def moveAlong (m : Motion F R D) (γ : R →ₐ[F] F[X]) : R →ₐ[F] D[X] :=
  m.act ((aeval X).comp γ) CAlgHom

theorem moveAlong_eval (m : Motion F R D) (γ : R →ₐ[F] F[X]) (c : F) :
    (evaluate F (algebraMap F D c)).comp (moveAlong m γ) = m.translated (Motion.atPoint γ c) := by
  let q := evaluate F (algebraMap F D c)
  have hc : q.comp CAlgHom = AlgHom.id F D := AlgHom.ext fun x => aeval_C _ x
  have hx : q X = algebraMap F D c := aeval_X _
  have hv : q.comp ((aeval X).comp γ) = (Algebra.ofId F D).comp (Motion.atPoint γ c) := by
    rw [← AlgHom.comp_assoc,← aeval_algHom,hx]
    exact AlgHom.ext fun x => Motion.path_eval c x D
  change q.comp (m.act _ _) = _
  rw [m.natural,hc,hv]
  rfl

/-- For any two good members of a path set the inverse images have identical
classes, even if either translating point lies outside the generic open. -/
theorem joined_at_good_points [IsDomain D] (m : Motion F R D) (S : Paths F R) (I : Ideal R)
    {z w : R →ₐ[F] F} (hz : z ∈ S.points) (hw : w ∈ S.points)
    (ha : FirstIntersection (m.translated z) I) (hb : FirstIntersection (m.translated w) I) :
    Joined F (m.pulled I z) (m.pulled I w) := by
  obtain ⟨γ,h0,h1⟩ := S.connect z hz w hw
  have he := moveAlong_eval m γ 0
  have hf := moveAlong_eval m γ 1
  rw [map_zero,h0] at he
  rw [map_one,h1] at hf
  unfold Motion.pulled
  rw [← he,← hf]
  exact path_joined _ _ (by rw [he];exact ha) (by rw [hf];exact hb)

#print axioms parameter_joined
#print axioms path_joined
#print axioms joined_at_good_points

end GraphPath

/-!
## Moving prime cycles into position for a fixed graph

A left translation in the given path set takes a prime cycle to an equivalent
prime cycle. Changing the first factor of the product transfers the normal-cone
calculation back to the graph of the original morphism.
-/

section Move

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]

/-- The ideal extended from a section meets the kernel of the retraction
in their product. -/
theorem split_intersection (j : R →ₐ[F] A) (p : A →ₐ[F] B) (u : B →ₐ[F] A)
    (hu : ∀ x, p (u x) = x) (hj : ∀ x, u (p (j x)) = j x) (I : Ideal R) :
    RingHom.ker p ⊓ I.map j = RingHom.ker p * I.map j := by
  refine le_antisymm ?_ Ideal.mul_le_inf
  have he (x : A) (hx : x ∈ I.map j) : x - u (p x) ∈ RingHom.ker p * I.map j := by
    change x ∈ Submodule.span A (j '' (I : Set R)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,_,rfl⟩ := hy
      rw [hj,sub_self]
      exact Ideal.zero_mem _
    | zero =>
      rw [map_zero,map_zero,sub_self]
      exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hx hy
    | smul a x hx he =>
      have hk : a - u (p a) ∈ RingHom.ker p := by rw [RingHom.mem_ker,map_sub,hu,sub_self]
      rw [smul_eq_mul,map_mul,map_mul,
        show a*x - u (p a)*u (p x) = (a-u (p a))*x + u (p a)*(x-u (p x)) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hk hx) (Ideal.mul_mem_left _ _ he)
  intro x hx
  have hz := he x hx.2
  rwa [show p x = 0 from hx.1,map_zero,sub_zero] at hz

theorem first_equiv (e : R ≃ₐ[F] D) (I : Ideal R) : FirstIntersection e.toAlgHom I := by
  let p := graphMap e.toAlgHom
  let j : R →ₐ[F] R ⊗[F] D := includeLeft
  let u := j.comp e.symm.toAlgHom
  have hp (x : R) : p (j x) = e x := DFunLike.congr_fun (graph_left e.toAlgHom) x
  have hu (d : D) : p (u d) = d := (hp _).trans (e.apply_symm_apply d)
  have hj (x : R) : u (p (j x)) = j x := by
    rw [hp]
    exact congrArg j (e.symm_apply_apply x)
  exact split_intersection j p u hu hj I

theorem PowerIntersection.map {J L : Ideal A} (h : PowerIntersection J L)
    (e : A ≃ₐ[F] B) : PowerIntersection (J.map e.toAlgHom) (L.map e.toAlgHom) := by
  intro n
  rw [← Ideal.map_pow,← Ideal.map_mul,← h n]
  refine le_antisymm ?_ (Ideal.map_inf_le _)
  intro x hx
  obtain ⟨a,ha,ea⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hx.1
  obtain ⟨b,hb,eb⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hx.2
  obtain rfl := e.injective (ea.trans eb.symm)
  exact (Ideal.mem_map_iff_of_surjective _ e.surjective).mpr ⟨a,⟨ha,hb⟩,ea⟩

theorem powers_precompose (f : R →ₐ[F] D) (e : R ≃ₐ[F] R) (I : Ideal R)
    (h : PowerIntersection (graphIdeal (f.comp e.toAlgHom)) (productIdeal F D I)) :
    PowerIntersection (graphIdeal f) (productIdeal F D (I.map e.toAlgHom)) := by
  let w : R ⊗[F] D ≃ₐ[F] R ⊗[F] D := Algebra.TensorProduct.congr e AlgEquiv.refl
  have hl : w.toAlgHom.comp includeLeft = (includeLeft : R →ₐ[F] R ⊗[F] D).comp e.toAlgHom := by
    apply AlgHom.ext
    intro x
    change w (x ⊗ₜ[F] 1) = e x ⊗ₜ[F] 1
    unfold w
    rw [congr_apply,map_tmul,map_one]
    rfl
  have hr : w.toAlgHom.comp includeRight = (includeRight : D →ₐ[F] R ⊗[F] D) := by
    apply AlgHom.ext
    intro x
    change w (1 ⊗ₜ[F] x) = 1 ⊗ₜ[F] x
    unfold w
    rw [congr_apply,map_tmul,map_one]
    rfl
  have hw : (graphMap f).comp w.toAlgHom = graphMap (f.comp e.toAlgHom) := by
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc,hl,← AlgHom.comp_assoc,graph_left,graph_left]
    change ((graphMap f).comp w.toAlgHom).comp includeRight =
      (graphMap (f.comp e.toAlgHom)).comp includeRight
    rw [AlgHom.comp_assoc,hr,graph_right,graph_right]
  have hk : (graphIdeal (f.comp e.toAlgHom)).map w.toAlgHom = graphIdeal f := by
    have hc : graphIdeal (f.comp e.toAlgHom) = (graphIdeal f).comap w.toAlgHom := by
      ext x
      change graphMap (f.comp e.toAlgHom) x = 0 ↔ graphMap f (w x) = 0
      rw [← hw]
      rfl
    rw [hc,Ideal.map_comap_of_surjective w.toAlgHom w.surjective]
  have hp : (productIdeal F D I).map w.toAlgHom = productIdeal F D (I.map e.toAlgHom) := by
    rw [productIdeal,productIdeal,Ideal.map_mapₐ,hl,Ideal.map_mapₐ]
  rw [← hk,← hp]
  exact h.map w

variable {G : AffineGroup F R}

/-- Pullback by left multiplication by z (the inverse in leftPull cancels). -/
def leftIso (G : AffineGroup F R) (z : R →ₐ[F] F) : R ≃ₐ[F] R :=
  let g : G.Point F := ⟨z⟩
  AlgEquiv.ofAlgHom (Arc.leftPull g⁻¹) (Arc.leftPull g)
    (by rw [← Arc.leftPull_mul,inv_mul_cancel,Arc.leftPull_one])
    (by rw [← Arc.leftPull_mul,mul_inv_cancel,Arc.leftPull_one])

theorem translated_eq (x : G.Point D) (z : R →ₐ[F] F) :
    (right x).translated z = x.eval.comp (leftIso G z).toAlgHom := by
  let g : G.Point F := ⟨z⟩
  change (base D g * x).eval = (Point.extend x.eval ((base R g⁻¹)⁻¹ * G.generic)).eval
  rw [base_inv,inv_inv,map_mul,extend_base,extend_generic]

theorem translation_joined [IsDomain R] (G : AffineGroup F R) (S : Paths F R)
    (hs : G.ε ∈ S.points) {z : R →ₐ[F] F} (hz : z ∈ S.points) (I : Ideal R) :
    Joined F I (I.map (leftIso G z).toAlgHom) := by
  have he (w : R →ₐ[F] F) : (right G.generic).translated w = (leftIso G w).toAlgHom := by
    rw [translated_eq]
    rfl
  have h (w : R →ₐ[F] F) : FirstIntersection ((right G.generic).translated w) I :=
    (he w).symm ▸ first_equiv _ I
  have hj := joined_at_good_points (right G.generic) S I hs hz (h _) (h _)
  rw [Motion.pulled,Motion.pulled,right_id,he,show G.generic.eval = AlgHom.id F R from rfl] at hj
  have hi : I.map (AlgHom.id F R) = I := Ideal.map_id I
  rwa [hi] at hj

def movePrime (e : R ≃ₐ[F] R) (P : Component F R) : Component F R :=
  ⟨P.val.map e.toAlgHom,
    Ideal.map_isPrime_of_surjective e.surjective (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp e.injective]
      exact bot_le),
    (congrArg (fun d : Cardinal.{0} => d + 3)
      (Ideal.quotientEquivAlg P.val _ e rfl).trdeg_eq.symm).trans P.property.2⟩

/-- The original graph admits enough representatives with full normal cone. -/
theorem move_into_position [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]
    (x : G.Point D) (S : Paths F R) (hs : G.ε ∈ S.points) (P : Component F R) :
    Usually S fun z =>
      let Q := movePrime (leftIso G z) P
      Joined F P.val Q.val ∧ GraphCone x.eval Q.val ∧
        Q.val.map x.eval = (right x).pulled P.val z := by
  obtain ⟨s,hs',h⟩ := generic_powers (right x) P.val
  refine ⟨s,hs',?_⟩
  intro z hz hsz Q
  have hp := h z hsz
  rw [translated_eq] at hp
  refine ⟨translation_joined G S hs hz P.val,(powers_precompose x.eval _ _ hp).fullCone F,?_⟩
  change (P.val.map (leftIso G z).toAlgHom).map x.eval = _
  rw [Ideal.map_mapₐ,Motion.pulled,translated_eq]

#print axioms translation_joined
#print axioms move_into_position

end Move

/-!
## Pullback on the ordinary principal-divisor quotient

The test uses only the given morphism. Its cone map is the natural map from
the algebra of the graph cone restricted to the intersection to the algebra of
the cone of this intersection in the product of the prime and the source of
the morphism.
-/

section Transport

open AffineDivisor CharTwo CharTwo.AffineGroup
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}
  [Algebra.FiniteType F R] [Algebra.FiniteType F D]

variable (F R) in
def comparison : PrimeChow F R ≃ₗ[ℤ] OrdinaryChow F R :=
  Submodule.quotEquivOfEq _ _ (rational_eq_principal F R)

def primeClass (P : Component F R) : OrdinaryChow F R :=
  (principal F R).mkQ (Finsupp.single P 1)

variable (F) in
def schemeClass (I : Ideal D) (h : (codimThree F D).bound I) : OrdinaryChow F D :=
  (principal F D).mkQ (fundamental F I h)

theorem scheme_prime (P : Component F R) :
    schemeClass F P.val (Or.inr P.property.2.le) = primeClass P := by
  exact congrArg (principal F R).mkQ (fundamental_prime F P)

theorem scheme_congr {I J : Ideal D} (h : I = J) (hi : (codimThree F D).bound I)
    (hj : (codimThree F D).bound J) : schemeClass F I hi = schemeClass F J hj := by
  subst J
  rfl

theorem scheme_joined {I J : Ideal D} (h : Joined F I J) (hi : (codimThree F D).bound I)
    (hj : (codimThree F D).bound J) : schemeClass F I hi = schemeClass F J hj := by
  have he := h.rationally_equivalent hi hj
  rw [rational_eq_principal] at he
  rw [schemeClass,schemeClass,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr he

theorem prime_joined {P Q : Component F R} (h : Joined F P.val Q.val) :
    primeClass P = primeClass Q := by
  rw [← scheme_prime,← scheme_prime Q]
  exact scheme_joined h _ _

omit [Algebra.FiniteType F R] [Algebra.FiniteType F D] in
theorem ext_primes {φ ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D}
    (h : ∀ P : Component F R, φ (primeClass P) = ψ (primeClass P)) : φ = ψ := by
  let q := (principal F R).mkQ
  have he : φ.comp q = ψ.comp q := by
    apply Finsupp.lhom_ext
    intro P n
    rw [show Finsupp.single P n = n • Finsupp.single P (1 : ℤ) from by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul]
    exact congrArg (n • ·) (h P)
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := (principal F R).mkQ_surjective x
  exact LinearMap.congr_fun he u

def transport (φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D) :
    OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D :=
  (comparison F D).toLinearMap.comp (φ.comp (comparison F R).symm.toLinearMap)

theorem transport_apply (φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D) (v : PrimeChow F R) :
    transport φ (comparison F R v) = comparison F D (φ v) := by
  simp only [transport,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem transport_ne_zero {φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D} (h : φ ≠ 0) :
    transport φ ≠ 0 := by
  intro he
  apply h
  apply LinearMap.ext
  intro x
  apply (comparison F D).injective
  rw [← transport_apply,he,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

theorem transport_value {φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D}
    {P : Component F R} {I : Ideal D} {hi : (codimThree F D).bound I}
    (h : φ ((rational F R).mkQ (Finsupp.single P 1)) = (rational F D).mkQ (fundamental F I hi)) :
    transport φ (primeClass P) = schemeClass F I hi := by
  change transport φ (comparison F R ((rational F R).mkQ (Finsupp.single P 1))) = _
  rw [transport_apply,h]
  rfl

/-- A test of a homomorphism on proper graph intersections for which the
canonical closed immersion of cones is an isomorphism. -/
def GraphRule (f : R →ₐ[F] D) (ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D) : Prop :=
  ∀ P : Component F R,
    Function.Bijective (restrictedMap F (graphIdeal f) (productIdeal F D P.val)) →
    ∀ h : (codimThree F D).bound (P.val.map f),
      ψ (primeClass P) = schemeClass F (P.val.map f) h

/-- The testing primes generate, even with a single representative per prime. -/
def Enough (f : R →ₐ[F] D) : Prop :=
  ∀ P : Component F R, ∃ Q : Component F R, primeClass P = primeClass Q ∧
    Function.Bijective (restrictedMap F (graphIdeal f) (productIdeal F D Q.val)) ∧
    (codimThree F D).bound (Q.val.map f)

omit [Algebra.FiniteType F R] in
theorem Enough.unique {f : R →ₐ[F] D} (g : Enough f)
    {φ ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D} (h : GraphRule f φ)
    (k : GraphRule f ψ) : φ = ψ := by
  apply ext_primes
  intro P
  obtain ⟨Q,hq,hc,hb⟩ := g P
  rw [hq,h Q hc hb,k Q hc hb]

variable [IsDomain R] {x : G.Point D} {S : Paths F R}
    {φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D}

theorem enough_of_onPrimes (hs : G.ε ∈ S.points) (h : OnPrimes (right x) S φ) :
    Enough x.eval := by
  intro P
  obtain ⟨z,_,⟨hj,hc,he⟩,hb,_⟩ := ((move_into_position x S hs P).both (h P)).get
  exact ⟨movePrime (leftIso G z) P,prime_joined hj,
    (fullCone_iff_bijective (F := F) _ _).mp hc,he.symm ▸ hb⟩

variable [IsDomain D]

/-- The single first intersection condition already forces the value. -/
theorem first_value (hs : G.ε ∈ S.points) (h : OnPrimes (right x) S φ)
    (P : Component F R) (ha : FirstIntersection x.eval P.val)
    (hi : (codimThree F D).bound (P.val.map x.eval)) :
    transport φ (primeClass P) = schemeClass F (P.val.map x.eval) hi := by
  obtain ⟨z,hz,⟨hb,he⟩,hc⟩ :=
    ((h P).both (Usually.open_set (generic_graph_cone (right x) P.val))).get
  have hj := joined_at_good_points (right x) S P.val hz hs hc.first (by rw [right_id]; exact ha)
  have he' : (right x).pulled P.val G.ε = P.val.map x.eval := by rw [Motion.pulled,right_id]
  rw [he'] at hj
  exact (transport_value he).trans (scheme_joined hj hb hi)

theorem graph_rule (hs : G.ε ∈ S.points) (h : OnPrimes (right x) S φ) :
    GraphRule x.eval (transport φ) := by
  intro P hc
  have hg : GraphCone x.eval P.val := (fullCone_iff_bijective (F := F) _ _).mpr hc
  exact first_value hs h P hg.first

#print axioms first_value
#print axioms graph_rule
#print axioms enough_of_onPrimes

omit [IsDomain D] in
/-- For arbitrary morphisms into the group one can choose the representative
without first constructing any Chow homomorphism. -/
theorem proper_move (x : G.Point D) (S : Paths F R) (hs : G.ε ∈ S.points)
    (hd : Motion.DimensionThree F D) (P : Component F R) :
    Usually S fun z =>
      let Q := movePrime (leftIso G z) P
      primeClass P = primeClass Q ∧
      Function.Bijective (restrictedMap F (graphIdeal x.eval) (productIdeal F D Q.val)) ∧
      Q.val.map x.eval = (right x).pulled P.val z ∧ Module.Finite F (D ⧸ Q.val.map x.eval) := by
  have hf := (right x).general_finite hd P.val (Or.inr P.property.2.le)
  obtain ⟨s,hn,h⟩ := (move_into_position x S hs P).both (Usually.open_set hf)
  refine ⟨s,hn,fun z hz hsz => ?_⟩
  obtain ⟨⟨hj,hc,he⟩,hm⟩ := h z hz hsz
  exact ⟨prime_joined hj,(fullCone_iff_bijective (F := F) _ _).mp hc,he,he.symm ▸ hm⟩

omit [IsDomain D] in
theorem enough_of_dimension (x : G.Point D) (S : Paths F R) (hs : G.ε ∈ S.points)
    (hd : Motion.DimensionThree F D) (hd' : trdeg F D = 3) : Enough x.eval := by
  intro P
  obtain ⟨z,_,he,hc,_,hm⟩ := (proper_move x S hs hd P).get
  refine ⟨movePrime (leftIso G z) P,he,hc,?_⟩
  rw [codim_zero hd']
  exact hm

/-- With the threefold dimension bound, the path-free criterion and the
release's translating prescription are equivalent for every homomorphism. -/
theorem onPrimes_iff_graph_rule (hs : G.ε ∈ S.points) (hd : Motion.DimensionThree F D)
    (hd' : trdeg F D = 3) :
    OnPrimes (right x) S φ ↔ GraphRule x.eval (transport φ) := by
  refine ⟨graph_rule hs,?_⟩
  intro h P
  obtain ⟨s,hn,hz⟩ := proper_move x S hs hd P
  refine ⟨s,hn,fun z hsz hzs => ?_⟩
  let Q := movePrime (leftIso G z) P
  obtain ⟨he,hc,hq,hm⟩ := hz z hsz hzs
  have hb : (codimThree F D).bound (Q.val.map x.eval) := by rw [codim_zero hd']; exact hm
  have hb' : (codimThree F D).bound ((right x).pulled P.val z) := hq ▸ hb
  refine ⟨hb',(comparison F D).injective ?_⟩
  rw [← transport_apply]
  change transport φ (primeClass P) = schemeClass F ((right x).pulled P.val z) hb'
  rw [he,h Q hc hb]
  exact scheme_congr hq _ _

#print axioms enough_of_dimension
#print axioms onPrimes_iff_graph_rule

end Transport

/-!
## Lemma 10.4 with principal divisors and the fixed graph

No choices of translating points occur in the conclusion. The nonzero class
can be taken to be a single prime with an isomorphism of the actual cones.
-/

section Lemma104

open AffineDivisor CharTwo CharTwo.AffineGroup
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}
  [Algebra.FiniteType F R] [Algebra.FiniteType F D]

/-- The pullback is nonzero already on one prime with full cone. -/
def DetectedPrime (f : R →ₐ[F] D) : Prop :=
  ∃ P : Component F R,
    Function.Bijective (restrictedMap F (graphIdeal f) (productIdeal F D P.val)) ∧
    ∃ h : (codimThree F D).bound (P.val.map f), schemeClass F (P.val.map f) h ≠ 0

omit [Algebra.FiniteType F R] in
theorem detected_prime {f : R →ₐ[F] D} {φ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D}
    (he : Enough f) (h : GraphRule f φ) (hn : φ ≠ 0) : DetectedPrime f := by
  by_contra hz
  apply hn
  apply ext_primes
  intro P
  obtain ⟨Q,hq,hc,hb⟩ := he P
  rw [hq,h Q hc hb,LinearMap.zero_apply]
  exact by_contradiction fun hm => hz ⟨Q,hc,hb,hm⟩

/-- All assertions use the ordinary quotient and the original graph. -/
def GraphDetected (G : AffineGroup F R) (D : Type) [CommRing D] [Algebra F D]
    [Algebra.FiniteType F D] : Prop :=
  ∃ (ι : G.Involutions →ₐ[F] D) (ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D),
    let f := ι.comp (Inversion.restrict G.σ)
    ψ ≠ 0 ∧ Enough f ∧ GraphRule f ψ ∧ (∀ χ, GraphRule f χ → χ = ψ) ∧
    DetectedPrime f ∧
    ∀ P : Component F R, FirstIntersection f P.val →
      ∀ h : (codimThree F D).bound (P.val.map f),
        ψ (primeClass P) = schemeClass F (P.val.map f) h

theorem graph_detected [IsDomain R] [IsDomain D] (h : PrimeDetected G D) :
    GraphDetected G D := by
  obtain ⟨ι,φ,hn,⟨S,hs⟩,he⟩ := h
  have hp := (he S hs).1
  have hg := graph_rule hs hp
  have hm := enough_of_onPrimes hs hp
  have hu := transport_ne_zero hn
  exact ⟨ι,transport φ,hu,hm,hg,fun _ hχ => hm.unique hχ hg,
    detected_prime hm hg hu,first_value hs hp⟩

open CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
variable {k : Type} [Field k] [Algebra k A] {H : AffineGroup k A}
   [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : H.Flag} {d : T.Data}

theorem lemma10_4_graph (hs : Semisimple H) (hc : SimplyConnected H) (h : SmallDiagram d) :
    let E := Imperfect k
    let D := Three (parameter k 0) (parameter k 1)
    let _ : Algebra.FiniteType E (E ⊗[k] A) := Algebra.FiniteType.baseChange E
    let _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
    Algebra.FiniteType E D ∧ IsDomain D ∧ Rep.InfSmooth E D ∧ trdeg E D = 3 ∧
    (∀ (L : Type) [Field L] [Algebra E L] [IsAlgClosed L],
      Nonempty ((L ⊗[E] D) ≃ₐ[L] MvPolynomial (Fin 3) L)) ∧
    GraphDetected (H.extendField E) D := by
  let := hs.reductive.domain
  let : CharP (Imperfect k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Imperfect k)).injective 2
  let : Algebra.FiniteType (Imperfect k) (Imperfect k ⊗[k] A) :=
    Algebra.FiniteType.baseChange (Imperfect k)
  let := (hs.reductive.extendField (Imperfect k)).domain
  obtain ⟨hi,hs',hd,hg,he⟩ := lemma10_4_prime hs hc h
  let _ := hi
  exact ⟨inferInstance,hi,hs',hd,hg,graph_detected he⟩

#print axioms detected_prime
#print axioms graph_detected
#print axioms lemma10_4_graph

end Lemma104

/-!
## Associated graded of the product with an affine scheme over a field

The second factor need only be a commutative algebra. A vector-space basis
extracts the coefficient of a chosen coordinate of a homogeneous class,
even when that algebra is nonreduced.
-/

section GrBase

open CharTwo CharTwo.Symbol PhaseTwo.Orbit Algebra.TensorProduct
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]

variable (F) in
def grZero (J : Ideal A) : A →ₐ[F] Gr (adic J) where
  __ := grBase (adic J)
  commutes' _ := rfl

variable (F D) in
/-- The canonical map obtained by flat extension of the coefficient field. -/
def gradedBase (J : Ideal R) :
    Gr (adic J) ⊗[F] D →ₐ[F] Gr (adic (productIdeal F D J)) :=
  Algebra.TensorProduct.lift
    (gradedQuot (includeLeft : R →ₐ[F] R ⊗[F] D) J)
    ((grZero F (productIdeal F D J)).comp includeRight) (fun _ _ => Commute.all _ _)

variable (F D) in
theorem include_power (J : Ideal R) (n : ℕ) :
    adic (productIdeal F D J) n = (J^n).map (algebraMap R (R ⊗[F] D)) := by
  rw [Ideal.map_pow]
  rfl

theorem tmul_power {J : Ideal R} {n : ℕ} {x : R} (hx : x ∈ adic J n) (d : D) :
    x ⊗ₜ[F] d ∈ adic (productIdeal F D J) n := by
  rw [include_power]
  have h := (Ideal.map (algebraMap R (R ⊗[F] D)) (J^n)).mul_mem_right
    (1 ⊗ₜ[F] d) (Ideal.mem_map_of_mem _ (show x ∈ J^n from hx))
  change (x ⊗ₜ[F] (1 : D)) * (1 ⊗ₜ[F] d) ∈ _ at h
  rwa [tmul_mul_tmul,mul_one,one_mul] at h

theorem gradedBase_term {J : Ideal R} {n : ℕ} {x : R} (hx : x ∈ adic J n) (d : D) :
    gradedBase F D J (term (adic J) n x hx ⊗ₜ[F] d) =
    term (adic (productIdeal F D J)) n (x ⊗ₜ[F] d) (tmul_power hx d) := by
  erw [gradedBase,lift_tmul,gradedQuot_term]
  change term (adic (productIdeal F D J)) n (x ⊗ₜ[F] (1 : D)) _ *
    term (adic (productIdeal F D J)) 0 (1 ⊗ₜ[F] d) _ = _
  erw [term_mul]
  exact term_congr _ (by rw [tmul_mul_tmul,mul_one,one_mul])

variable {ι : Type}

theorem basis_expand (b : Module.Basis ι F D) (y : R ⊗[F] D) :
    ∑ i ∈ ((b.baseChange R).repr y).support,
      (b.baseChange R).coord i y ⊗ₜ[F] b i = y := by
  have h := (b.baseChange R).linearCombination_repr y
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
  simpa only [Module.Basis.coord_apply,Module.Basis.baseChange_apply,
    _root_.TensorProduct.smul_tmul',smul_eq_mul,mul_one] using h

theorem coord_power {J : Ideal R} {n : ℕ} {y : R ⊗[F] D}
    (hy : y ∈ adic (productIdeal F D J) n) (l : R ⊗[F] D →ₗ[R] R) :
    l y ∈ adic J n := by
  rw [include_power,free_criterion] at hy
  exact hy l

theorem term_sum (J : Ideal R) {n : ℕ} (s : Finset ι) (a : ι → R)
    (ha : ∀ i, a i ∈ adic J n) :
    ∑ i ∈ s, term (adic J) n (a i) (ha i) =
      term (adic J) n (∑ i ∈ s, a i) (Ideal.sum_mem _ (fun i _ => ha i)) := by
  induction s using Finset.induction_on with
  | empty => exact (term_zero _ _ _).symm
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,ih,term_add]
    exact term_congr _ (Finset.sum_insert hi).symm

variable (F D) in
theorem gradedBase_surj (J : Ideal R) : Function.Surjective (gradedBase F D J) := by
  intro z
  induction z using gr_induction _ with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  | hom n y hy =>
    let b := Module.Free.chooseBasis F D
    let s := ((b.baseChange R).repr y).support
    let a := fun i => (b.baseChange R).coord i y
    have ha (i) : a i ∈ adic J n := coord_power hy _
    refine ⟨∑ i ∈ s, term (adic J) n (a i) (ha i) ⊗ₜ[F] b i,?_⟩
    rw [map_sum]
    simp only [gradedBase_term]
    rw [term_sum]
    exact term_congr _ (basis_expand b y)

theorem gradedBase_proj (J : Ideal R) (n : ℕ) (u : Gr (adic J)) (d : D) :
    proj (adic (productIdeal F D J)) n (gradedBase F D J (u ⊗ₜ[F] d)) =
      gradedBase F D J (proj (adic J) n u ⊗ₜ[F] d) := by
  induction u using gr_induction _ with
  | zero => simp
  | add v w hv hw =>
    rw [_root_.TensorProduct.add_tmul,map_add,map_add,hv,hw,map_add,
      _root_.TensorProduct.add_tmul,map_add]
  | hom m x hx =>
    rw [gradedBase_term,proj_term,proj_term]
    split
    · exact (gradedBase_term hx d).symm
    · simp

theorem coord_sum (b : Module.Basis ι F D) (s : Finset ι) (a : ι → R) {i : ι}
    (hi : i ∈ s) :
    (b.baseChange R).coord i (∑ j ∈ s, a j ⊗ₜ[F] b j) = a i := by
  rw [map_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [Module.Basis.coord_apply,Module.Basis.baseChange_repr_tmul,
      Module.Basis.repr_self_apply,ite_eq_left rfl,one_smul]
  intro j _ hji
  rw [Module.Basis.coord_apply,Module.Basis.baseChange_repr_tmul,
    Module.Basis.repr_self_apply,ite_eq_right hji,zero_smul]

theorem gradedBase_independent (J : Ideal R) (b : Module.Basis ι F D) (s : Finset ι)
    (u : ι → Gr (adic J)) (h : gradedBase F D J (∑ j ∈ s, u j ⊗ₜ[F] b j) = 0)
    (i : ι) (hi : i ∈ s) : u i = 0 := by
  apply gr_ext_zero
  intro n
  choose a ha he using fun j =>
    (mem_homogeneous (adic J) (q := n) (x := proj (adic J) n (u j))).mp ⟨u j,rfl⟩
  have hp := congrArg (proj (adic (productIdeal F D J)) n) h
  rw [map_sum,map_sum,map_zero] at hp
  simp only [gradedBase_proj,← he,gradedBase_term] at hp
  rw [term_sum,term_eq_zero_iff] at hp
  have hm := coord_power hp ((b.baseChange R).coord i)
  rw [coord_sum b s a hi] at hm
  rwa [← he,term_eq_zero_iff]

variable (F D) in
theorem gradedBase_bijective (J : Ideal R) : Function.Bijective (gradedBase F D J) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,gradedBase_surj F D J⟩
  intro x hx
  let b := Module.Free.chooseBasis F D
  rw [← basis_expand b x] at hx ⊢
  apply Finset.sum_eq_zero
  intro i hi
  rw [gradedBase_independent J b _ (fun j => (b.baseChange _).coord j x) hx i hi,
    _root_.TensorProduct.zero_tmul]

#print axioms gradedBase_bijective

end GrBase

/-!
## The actual normal bundle of a map to a smooth affine group

The graph becomes the identity section by the fiberwise translation
(y,d) ↦ (y x(d)⁻¹,d). The resulting trivialization is over Spec D.
-/

section Normal

open CharTwo CharTwo.AffineGroup CharTwo.Symbol PhaseTwo.Orbit Algebra.TensorProduct
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]

def onProduct (u : R →ₐ[F] R ⊗[F] D) : R ⊗[F] D →ₐ[F] R ⊗[F] D :=
  Algebra.TensorProduct.lift u includeRight (fun _ _ => Commute.all _ _)

theorem product_left (u : R →ₐ[F] R ⊗[F] D) :
    (onProduct u).comp includeLeft = u := by
  apply AlgHom.ext
  intro a
  change onProduct u (a ⊗ₜ[F] 1) = _
  rw [onProduct,lift_tmul,map_one,mul_one]

theorem product_right (u : R →ₐ[F] R ⊗[F] D) :
    (onProduct u).comp includeRight = (includeRight : D →ₐ[F] R ⊗[F] D) := by
  apply AlgHom.ext
  intro d
  change onProduct u (1 ⊗ₜ[F] d) = _
  rw [onProduct,lift_tmul,map_one,one_mul]

def shear (m : Motion F R D) : R ⊗[F] D ≃ₐ[F] R ⊗[F] D :=
  AlgEquiv.ofAlgHom (onProduct (m.rev includeLeft includeRight))
    (onProduct (m.act includeLeft includeRight)) (by
      apply Algebra.TensorProduct.ext
      · rw [AlgHom.comp_assoc,product_left,m.natural,product_left,product_right,
          m.cancel,AlgHom.id_comp]
      change ((onProduct (m.rev includeLeft includeRight)).comp (onProduct (m.act includeLeft includeRight))).comp includeRight = (includeRight : D →ₐ[F] R ⊗[F] D)
      rw [AlgHom.comp_assoc,product_right,product_right]) (by
      apply Algebra.TensorProduct.ext
      · rw [AlgHom.comp_assoc,product_left,m.natural_rev,product_left,product_right,
          m.inverse,AlgHom.id_comp]
      change ((onProduct (m.act includeLeft includeRight)).comp (onProduct (m.rev includeLeft includeRight))).comp includeRight = (includeRight : D →ₐ[F] R ⊗[F] D)
      rw [AlgHom.comp_assoc,product_right,product_right])

theorem shear_right (m : Motion F R D) :
    (shear m).toAlgHom.comp includeRight = (includeRight : D →ₐ[F] R ⊗[F] D) :=
  product_right _

theorem shear_left (m : Motion F R D) :
    (shear m).toAlgHom.comp includeLeft = m.projection (AlgHom.id F R) :=
  product_left _

variable {G : AffineGroup F R}

theorem shear_graph (x : G.Point D) :
    (productIdeal F D G.m).map (shear (right x)).toAlgHom = graphIdeal x.eval := by
  rw [productIdeal,Ideal.map_mapₐ,shear_left]
  have he := (right x).eval_ker G.ε
  change graphIdeal ((right x).translated G.ε) = _ at he
  rw [right_id] at he
  exact he.symm

theorem gradedQuot_bijective (e : A ≃ₐ[F] B) (J : Ideal A) :
    Function.Bijective (gradedQuot e.toAlgHom J) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,gradedQuot_surj J e.surjective⟩
  intro u hu
  have he (n : ℕ) (v : Gr (adic J)) :
      gradedQuot e.toAlgHom J (proj (adic J) n v) =
        proj (adic (J.map e.toAlgHom.toRingHom)) n (gradedQuot e.toAlgHom J v) := by
    induction v using gr_induction _ with
    | zero => rw [map_zero,map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | hom q a ha =>
      rw [gradedQuot_term,proj_term,proj_term]
      split
      · exact gradedQuot_term _ _ ha
      · exact map_zero _
  apply gr_ext_zero
  intro n
  obtain ⟨a,ha,h⟩ := (mem_homogeneous (adic J) (q := n)
    (x := proj (adic J) n u)).mp ⟨u,rfl⟩
  have hq := he n u
  rw [hu,map_zero,← h,gradedQuot_term,term_eq_zero_iff,adic,← Ideal.map_pow] at hq
  obtain ⟨b,hb,eb⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hq
  obtain rfl := e.injective eb
  rwa [← h,term_eq_zero_iff]

def gradedChange (e : A ≃ₐ[F] B) {J : Ideal A} {K : Ideal B} (he : J.map e.toAlgHom = K) :
    Gr (adic J) ≃ₐ[F] Gr (adic K) :=
  (AlgEquiv.ofBijective _ (gradedQuot_bijective e J)).trans
    (changeGr F (congrArg adic he))

theorem gradedChange_term (e : A ≃ₐ[F] B) {J : Ideal A} {K : Ideal B}
    (he : J.map e.toAlgHom = K) {n : ℕ} {a : A} (ha : a ∈ adic J n) :
    gradedChange e he (term (adic J) n a ha) =
      term (adic K) n (e a) (by
        rw [← he,adic,← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ ha) := by
  subst K
  exact gradedQuot_term _ _ ha

/-- Projection of the graph cone to its base D on coordinate rings. -/
def bundleProj (f : R →ₐ[F] D) : D →ₐ[F] Gr (adic (graphIdeal f)) :=
  (grZero F (graphIdeal f)).comp includeRight

theorem gr_graph (f : R →ₐ[F] D) :
    (bundleProj f).comp (graphMap f) = grZero F (graphIdeal f) := by
  apply AlgHom.ext
  intro a
  let b := (includeRight : D →ₐ[F] R ⊗[F] D) (graphMap f a)
  change grBase (adic (graphIdeal f)) b = grBase (adic (graphIdeal f)) a
  rw [← sub_eq_zero,← map_sub]
  apply (term_eq_zero_iff _ (mem_zero _ _)).mpr
  rw [adic,pow_one]
  change graphMap f (b-a) = 0
  rw [map_sub,show graphMap f b = graphMap f a from
    DFunLike.congr_fun (graph_right f) _,sub_self]

theorem restriction_graph (f : R →ₐ[F] D) (I : Ideal R) :
    restriction (graphIdeal f) (productIdeal F D I) = (I.map f).map (bundleProj f) := by
  rw [← graph_image f I,Ideal.map_mapₐ,gr_graph]
  rfl

variable [CharP F 2] [Algebra.FiniteType F R]

/-- Trivialization using the actual tangent coordinates at the identity. -/
def normalCoordinates (x : G.Point D) (smooth : G.Smooth) :
    (G.Q ⊗[F] D) ≃ₐ[F] Gr (adic (graphIdeal x.eval)) :=
  (Algebra.TensorProduct.congr (G.adicIso smooth).symm (AlgEquiv.refl : D ≃ₐ[F] D)).trans
    ((AlgEquiv.ofBijective _ (gradedBase_bijective F D G.m)).trans
      (gradedChange (shear (right x)) (shear_graph x)))

theorem normal_tmul (x : G.Point D) (smooth : G.Smooth) {n : ℕ} {a : R}
    (ha : a ∈ adic G.m n) (d : D) :
    ∃ h, normalCoordinates x smooth
        (G.adicIso smooth (term (adic G.m) n a ha) ⊗ₜ[F] d) =
      term (adic (graphIdeal x.eval)) n (shear (right x) (a ⊗ₜ[F] d)) h := by
  refine ⟨?_,?_⟩
  · have hg := tmul_power (F := F) ha d
    rw [← shear_graph x,adic,← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hg
  unfold normalCoordinates
  erw [AlgEquiv.trans_apply,congr_apply,map_tmul,AlgEquiv.symm_apply_apply,
    AlgEquiv.trans_apply]
  change gradedChange _ (shear_graph x) (gradedBase F D G.m
    (term (adic G.m) n a ha ⊗ₜ[F] d)) = _
  rw [gradedBase_term,gradedChange_term]

theorem normal_over (x : G.Point D) (smooth : G.Smooth) :
    (normalCoordinates x smooth).toAlgHom.comp includeRight = bundleProj x.eval := by
  apply AlgHom.ext
  intro d
  have h := normal_tmul x smooth (mem_zero (adic G.m) 1) d
  rw [term_one,map_one] at h
  obtain ⟨_,he⟩ := h
  refine he.trans (term_congr _ ?_)
  exact DFunLike.congr_fun (shear_right (right x)) d

/-- The cone ideal in the product of the tangent space and D. -/
def inBundle (x : G.Point D) (smooth : G.Smooth) (I : Ideal R) : Ideal (G.Q ⊗[F] D) :=
  RingHom.ker ((coneMap F (graphIdeal x.eval) (productIdeal F D I)).comp
    (normalCoordinates x smooth).toAlgHom)

theorem cone_is_bundle (x : G.Point D) (smooth : G.Smooth) (I : Ideal R) :
    GraphCone x.eval I ↔
      inBundle x smooth I = (I.map x.eval).map (includeRight : D →ₐ[F] G.Q ⊗[F] D) := by
  let e := normalCoordinates x smooth
  let K := RingHom.ker (coneMap F (graphIdeal x.eval) (productIdeal F D I))
  let L := (I.map x.eval).map (includeRight : D →ₐ[F] G.Q ⊗[F] D)
  have hm : inBundle x smooth I = K.comap e.toAlgHom := by ext; rfl
  have hr : L.map e.toAlgHom = restriction (graphIdeal x.eval) (productIdeal F D I) := by
    unfold L e
    rw [restriction_graph,Ideal.map_mapₐ,normal_over]
  change K = restriction (graphIdeal x.eval) (productIdeal F D I) ↔ inBundle x smooth I = L
  rw [← hr,hm]
  constructor
  · intro h
    rw [h,Ideal.comap_map_of_bijective e.toAlgHom e.bijective]
  intro h
  rw [← h,Ideal.map_comap_of_surjective e.toAlgHom e.surjective]

#print axioms normal_over
#print axioms cone_is_bundle

end Normal

/-!
## Intersecting an arbitrary cycle in a product with general constant sections

The ideal belongs to the entire product. It need not come from either factor.
-/

section BundleSlice

open CharTwo.OrbitOpen Algebra.TensorProduct PhaseTwo.Parity
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]

variable (D) in
/-- Evaluation on a constant section. -/
def atVector (z : R →ₐ[F] F) : R ⊗[F] D →ₐ[F] D :=
  graphMap ((Algebra.ofId F D).comp z)

theorem vector_right (z : R →ₐ[F] F) :
    (atVector D z).comp includeRight = AlgHom.id F D := graph_right _

theorem vector_left (z : R →ₐ[F] F) :
    (atVector D z).comp includeLeft = (Algebra.ofId F D).comp z := graph_left _

theorem vector_ker (z : R →ₐ[F] F) :
    RingHom.ker (atVector D z) = fiberIdeal (includeLeft : R →ₐ[F] R ⊗[F] D) z := by
  let m : Motion F R D := {
    act := fun y _ => y
    rev := fun y _ => y
    cancel := fun _ _ => rfl
    inverse := fun _ _ => rfl
    natural := fun _ _ _ => rfl }
  exact m.eval_ker z

theorem vector_onto (z : R →ₐ[F] F) : Function.Surjective (atVector D z) :=
  graph_surjective _

theorem vector_factor {z : R →ₐ[F] F} (q : R ⊗[F] D →ₐ[F] B)
    (h : Over includeLeft z q) : q = (q.comp includeRight).comp (atVector D z) := by
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc,vector_left]
    apply AlgHom.ext
    intro a
    exact (h a).trans ((q.comp (includeRight : D →ₐ[F] R ⊗[F] D)).commutes (z a)).symm
  change q.comp includeRight = ((q.comp includeRight).comp (atVector D z)).comp includeRight
  rw [AlgHom.comp_assoc,vector_right,AlgHom.comp_id]

theorem vector_quotient (I : Ideal (R ⊗[F] D)) (z : R →ₐ[F] F) :
    let q := Ideal.Quotient.mkₐ F I
    ∃ u : ((R ⊗[F] D) ⧸ I) →ₐ[F] (D ⧸ I.map (atVector D z)),
      Function.Surjective u ∧ Over (q.comp includeLeft) z u := by
  intro q
  let p := Ideal.Quotient.mkₐ F (I.map (atVector D z))
  let u := Ideal.Quotient.liftₐ I (p.comp (atVector D z)) (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  have he : u.comp q = p.comp (atVector D z) := rfl
  refine ⟨u,?_,?_⟩
  · intro y
    obtain ⟨d,rfl⟩ := Ideal.Quotient.mkₐ_surjective F _ y
    obtain ⟨x,rfl⟩ := vector_onto (D := D) z d
    exact ⟨q x,rfl⟩
  intro a
  change ((u.comp q).comp includeLeft) a = _
  rw [he,AlgHom.comp_assoc,vector_left]
  exact p.commutes (z a)

variable {S : Paths F R} {I J : Ideal (R ⊗[F] D)}

theorem vector_generated {r : R ⊗[F] D →ₐ[F] A} {t : A} (hg : Generated F r t)
    {z : R →ₐ[F] F} {q : A →ₐ[F] B} (hq : Function.Surjective q)
    (ho : Over (r.comp includeLeft) z q) :
    Generated F ((q.comp r).comp includeRight) (q t) := by
  have he := vector_factor (z := z) (q.comp r) ho
  intro U ht hu y
  obtain ⟨x,rfl⟩ := hq y
  apply hg (U.comap q) ht
  intro a
  change (q.comp r) a ∈ U
  rw [he]
  exact hu _

theorem vector_equation {r : R ⊗[F] D →ₐ[F] A} {t : A} {c : F} (e : EndAt r t c I)
    (z : R →ₐ[F] F) :
    let q := Ideal.Quotient.mkₐ F (fiberIdeal (r.comp includeLeft) z)
    Equation ((q.comp r).comp includeRight) (q t) c (I.map (atVector D z)) := by
  intro q
  let p := Ideal.Quotient.mkₐ F (I.map (atVector D z))
  obtain ⟨l,hl,he⟩ := e.eqn.lift e.onto (p.comp (atVector D z)) (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  have hk : fiberIdeal (r.comp includeLeft) z ≤ RingHom.ker l := by
    apply over_kernel.mp
    intro a
    change ((l.comp r).comp includeLeft) a = _
    rw [he,AlgHom.comp_assoc,vector_left]
    exact p.commutes (z a)
  let f := Ideal.Quotient.liftₐ _ l hk
  have hq : f.comp q = l := rfl
  have hf : f.comp ((q.comp r).comp includeRight) = p := by
    rw [← AlgHom.comp_assoc,← AlgHom.comp_assoc,hq,he,AlgHom.comp_assoc,vector_right,
      AlgHom.comp_id]
  refine recognize ?_ f ?_ hf
  · intro C _ _ u hu
    have hv := vector_factor (z := z) (q.comp r) (quotient_over (r.comp includeLeft) z)
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨a,ha⟩ := (e.ker x).mp hx
    change u ((((q.comp r).comp includeRight).comp (atVector D z)) x) = 0
    rw [← hv,AlgHom.comp_apply,ha,map_mul,map_delta,map_mul,hu,zero_mul]
  rw [← map_delta]
  exact hl

variable [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]

theorem vector_family (h : Joined F I J) :
    Usually S fun z => Joined F (I.map (atVector D z)) (J.map (atVector D z)) := by
  obtain ⟨A,_,_,r,t,hg,e₀,e₁⟩ := h
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  let _ := finite_generated (r := r) hg
  let j := r.comp (includeLeft : R →ₐ[F] R ⊗[F] D)
  obtain ⟨s,hs,h₀⟩ := regular_locus j _ e₀.regular
  obtain ⟨v,hv,h₁⟩ := regular_locus j _ e₁.regular
  refine ⟨s*v,mul_ne_zero hs hv,?_⟩
  intro z _ hz
  rw [map_mul,mul_ne_zero_iff] at hz
  let q := Ideal.Quotient.mkₐ F (fiberIdeal j z)
  have hq := vector_generated (r := r) hg (z := z) (q := q)
    (Ideal.Quotient.mkₐ_surjective F _) (quotient_over j z)
  refine ⟨_,inferInstance,inferInstance,(q.comp r).comp includeRight,q t,hq,
    ⟨?_,vector_equation e₀ z,ring_onto hq _⟩,⟨?_,vector_equation e₁ z,ring_onto hq _⟩⟩
  · rw [← map_delta]
    exact h₀ z hz.1
  rw [← map_delta]
  exact h₁ z hz.2

theorem vector_residual (I : Ideal (R ⊗[F] D)) (x : R ⊗[F] D) :
    Usually S fun z =>
      residual (I.map (atVector D z)) (atVector D z x) = (residual I x).map (atVector D z) := by
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  obtain ⟨s,hs,h⟩ := generic_basis ((Ideal.Quotient.mkₐ F (cut I x)).comp
    (includeLeft : R →ₐ[F] R ⊗[F] D))
  exact ⟨s,hs,fun z _ hz => residual_image (vector_onto z) (vector_ker z) _ _ h hz⟩

theorem vector_transverse (I : Ideal (R ⊗[F] D)) :
    Usually S fun z => RingHom.ker (atVector D z) ⊓ I = RingHom.ker (atVector D z) * I := by
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  let j := (includeLeft : R →ₐ[F] R ⊗[F] D)
  obtain ⟨s,hs,h⟩ := generic_basis ((Ideal.Quotient.mkₐ F I).comp j)
  refine ⟨s,hs,fun z _ hz => ?_⟩
  have ha := (intersection_powers (Ideal.Quotient.mkₐ_surjective F I) h hz).first
  rw [show RingHom.ker (Ideal.Quotient.mkₐ F I) = I from Ideal.Quotient.mkₐ_ker F I] at ha
  dsimp only
  rw [vector_ker]
  exact ha

#print axioms vector_family
#print axioms vector_transverse

theorem vector_finite (hd : trdeg F (R ⊗[F] D) = trdeg F R + 3)
    (hi : (codimThree F (R ⊗[F] D)).bound I) :
    Usually S fun z => Module.Finite F (D ⧸ I.map (atVector D z)) := by
  rcases hi with rfl | hi
  · refine ⟨1,one_ne_zero,fun z _ _ => ?_⟩
    dsimp only
    rw [Ideal.map_top]
    let _ : Subsingleton (D ⧸ (⊤ : Ideal D)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  let j := (Ideal.Quotient.mkₐ F I).comp (includeLeft : R →ₐ[F] R ⊗[F] D)
  have hl : trdeg F ((R ⊗[F] D) ⧸ I) ≤ trdeg F R := by
    obtain ⟨m,hm⟩ := lt_aleph0.mp
      (show trdeg F ((R ⊗[F] D) ⧸ I) < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
    obtain ⟨n,hn⟩ := lt_aleph0.mp (show trdeg F R < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
    rw [hd,hm,hn] at hi
    rw [hm,hn]
    have he : m + 3 ≤ n + 3 := by exact_mod_cast hi
    exact_mod_cast Nat.le_of_add_le_add_right he
  obtain ⟨s,hs,h⟩ := generic_finite j hl
  refine ⟨s,hs,fun z _ hz => ?_⟩
  obtain ⟨q,hq,ho⟩ := vector_quotient I z
  exact h z hz _ q hq ho

omit [Algebra.FiniteType F R] [Algebra.FiniteType F D] in
theorem vector_empty (hd : trdeg F (R ⊗[F] D) = trdeg F R + 3)
    (hi : (codimThree F (R ⊗[F] D)).lower I) :
    Usually S fun z => I.map (atVector D z) = ⊤ := by
  rcases hi with rfl | hi
  · exact ⟨1,one_ne_zero,fun z _ _ => Ideal.map_top _⟩
  let j := (Ideal.Quotient.mkₐ F I).comp (includeLeft : R →ₐ[F] R ⊗[F] D)
  rw [hd] at hi
  have hl : trdeg F ((R ⊗[F] D) ⧸ I) < trdeg F R :=
    lt_of_not_ge fun he => hi.not_ge (add_le_add_left he _)
  obtain ⟨s,hs,h⟩ := generic_empty j hl
  refine ⟨s,hs,fun z _ hz => ?_⟩
  obtain ⟨q,_,ho⟩ := vector_quotient I z
  exact Ideal.Quotient.subsingleton_iff.mp (h z hz _ q ho)

#print axioms vector_finite

end BundleSlice

/-!
## The general-section map on ordinary Chow groups of a product

A single open set is not required to work for all cycles at once. In each
relation, finitely many nonempty principal opens can be intersected.
-/

section Section

open AffineDivisor Algebra.TensorProduct PhaseTwo.Parity Polynomial
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]

theorem ordinary_comparison (F R : Type) [Field F] [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] :
    ∃ e : CH3 F R ≃ₗ[ℤ] OrdinaryChow F R,
      ∀ I h, e (cl F _ I h) = schemeClass F I h := by
  obtain ⟨g,hg⟩ := prime_comparison F R
  refine ⟨g.trans (comparison F R),?_⟩
  intro I h
  rw [LinearEquiv.trans_apply,hg]
  rfl

theorem ordinary_descend [Algebra.FiniteType F R] {M : Type} [AddCommGroup M]
    (v : ∀ I, (codimThree F R).bound I → M)
    (small : ∀ I h, (codimThree F R).lower I → v I h = 0)
    (add : ∀ I x h g f, v I h = v (residual I x) g + v (cut I x) f)
    (hom : ∀ I J h g, Joined F I J → v I h = v J g) :
    ∃ φ : OrdinaryChow F R →ₗ[ℤ] M, ∀ I h, φ (schemeClass F I h) = v I h := by
  obtain ⟨e,he⟩ := ordinary_comparison F R
  obtain ⟨φ,hφ⟩ := descend F (codimThree F R) v small add hom
  refine ⟨φ.comp e.symm.toLinearMap,fun I h => ?_⟩
  rw [← he,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,hφ]

theorem scheme_split [Algebra.FiniteType F D] {I J K : Ideal D}
    (x : D) (hj : residual I x = J) (hk : cut I x = K)
    (hi : (codimThree F D).bound I) (hg : (codimThree F D).bound J)
    (hf : (codimThree F D).bound K) :
    schemeClass F I hi = schemeClass F J hg + schemeClass F K hf := by
  subst J K
  unfold schemeClass
  rw [fundamental_split F I x hi hg hf,map_add]

theorem scheme_lower [Algebra.FiniteType F D] {I : Ideal D}
    (h : (codimThree F D).bound I) (l : (codimThree F D).lower I) : schemeClass F I h = 0 := by
  unfold schemeClass
  rw [fundamental_lower F _ h l,map_zero]

theorem cut_map (f : R →ₐ[F] D) (I : Ideal R) (x : R) :
    cut (I.map f) (f x) = (cut I x).map f := by
  rw [cut,cut,Ideal.map_sup,Ideal.map_span,Set.image_singleton]

theorem vector_joined [IsDomain D] {S : Paths F R} {z w : R →ₐ[F] F}
    (I : Ideal (R ⊗[F] D)) (hz : z ∈ S.points) (hw : w ∈ S.points)
    (ha : RingHom.ker (atVector D z) ⊓ I = RingHom.ker (atVector D z) * I)
    (hb : RingHom.ker (atVector D w) ⊓ I = RingHom.ker (atVector D w) * I) :
    Joined F (I.map (atVector D z)) (I.map (atVector D w)) := by
  obtain ⟨γ,h0,h1⟩ := S.connect z hz w hw
  let u := (aeval (X : D[X])).comp γ
  have he (c : F) : (evaluate F (algebraMap F D c)).comp (pathGraph u) =
      atVector D (Motion.atPoint γ c) := by
    rw [eval_pathGraph,atVector]
    have hv : (evaluate F (algebraMap F D c)).comp u =
        (Algebra.ofId F D).comp (Motion.atPoint γ c) := by
      unfold u
      rw [← AlgHom.comp_assoc,← aeval_algHom,show evaluate F (algebraMap F D c) X =
        algebraMap F D c from aeval_X _]
      exact AlgHom.ext fun x => Motion.path_eval c x D
    rw [hv]
  have e₀ := he 0
  have e₁ := he 1
  rw [map_zero,h0] at e₀
  rw [map_one,h1] at e₁
  exact parameter_joined (pathGraph u) (fun d => ⟨_,pathGraph_right u d⟩) I _ _ e₀ e₁ ha hb

variable [IsDomain R] [IsDomain D] [Algebra.FiniteType F R] [Algebra.FiniteType F D]
  {S : Paths F R}

def SectionValue (S : Paths F R) (I : Ideal (R ⊗[F] D)) (v : OrdinaryChow F D) : Prop :=
  Usually S fun z => ∃ h : (codimThree F D).bound (I.map (atVector D z)),
    v = schemeClass F (I.map (atVector D z)) h

theorem section_exists (S : Paths F R) (hd : trdeg F (R ⊗[F] D) = trdeg F R + 3)
    (hd' : trdeg F D = 3) (I : Ideal (R ⊗[F] D)) (hi : (codimThree F (R ⊗[F] D)).bound I) :
    ∃ v, SectionValue S I v := by
  obtain ⟨s,hs,h⟩ := (vector_finite (S := S) hd hi).both (vector_transverse I)
  obtain ⟨z,hz,hz'⟩ := S.dense s hs
  have hb (w) (hw : w ∈ S.points) (hw' : w s ≠ 0) :
      (codimThree F D).bound (I.map (atVector D w)) := by
    rw [codim_zero hd']
    exact (h w hw hw').1
  refine ⟨schemeClass F _ (hb z hz hz'),s,hs,?_⟩
  intro w hw hw'
  exact ⟨hb w hw hw',scheme_joined (vector_joined I hz hw (h z hz hz').2 (h w hw hw').2) _ _⟩

attribute [local instance] tensor_finiteType

/-- Descent to all ordinary classes, including those represented by singular
closed subschemes. -/
theorem section_map (S : Paths F R) (hd : trdeg F (R ⊗[F] D) = trdeg F R + 3)
    (hd' : trdeg F D = 3) :
    ∃ φ : OrdinaryChow F (R ⊗[F] D) →ₗ[ℤ] OrdinaryChow F D,
      ∀ I h, SectionValue S I (φ (schemeClass F I h)) := by
  choose v hv using section_exists S hd hd'
  obtain ⟨φ,hφ⟩ := ordinary_descend v (by
    intro I h l
    obtain ⟨_,_,⟨hb,he⟩,ht⟩ := (Usually.both (hv I h) (vector_empty hd l)).get
    exact he.trans (scheme_lower hb (Or.inl ht))) (by
    intro I x h g f
    obtain ⟨z,_,⟨⟨⟨hb,he⟩,⟨hg,he'⟩⟩,⟨hf,he''⟩⟩,hr⟩ :=
      ((((Usually.both (hv I h) (hv _ g)).both (hv _ f)).both (vector_residual I x))).get
    rw [he,he',he'']
    exact scheme_split (atVector D z x) hr (cut_map _ _ _) hb hg hf) (by
    intro I J h g e
    obtain ⟨_,_,⟨⟨hb,he⟩,⟨hg,he'⟩⟩,hj⟩ :=
      ((Usually.both (hv I h) (hv J g)).both (vector_family e)).get
    exact he.trans ((scheme_joined hj _ _).trans he'.symm))
  exact ⟨φ,fun I h => (hφ I h).symm ▸ hv I h⟩

#print axioms ordinary_comparison
#print axioms section_map

end Section

/-!
## Flat extension of cycles along the projection

The nonreduced fiber is retained. No reduction to its set of closed points
is made when extending a cycle.
-/

section Flat

open AffineDivisor Algebra.TensorProduct
open scoped TensorProduct nonZeroDivisors

variable {D : Type} [CommRing D] [Algebra F D]

variable (F R) in
def cylinder (I : Ideal D) : Ideal (R ⊗[F] D) :=
  I.map (includeRight : D →ₐ[F] R ⊗[F] D)

theorem image_residual_equiv (e : A ≃ₐ[F] B) (I : Ideal A) (x : A) :
    (residual I x).map e.toAlgHom = residual (I.map e.toAlgHom) (e x) := by
  ext y
  obtain ⟨a,rfl⟩ := e.surjective y
  have he (J : Ideal A) (b : A) : e b ∈ J.map e.toAlgHom ↔ b ∈ J := by
    change b ∈ (J.map e.toAlgHom).comap e.toAlgHom ↔ _
    rw [Ideal.comap_map_of_bijective e.toAlgHom e.bijective]
  change e a ∈ (residual I x).map e.toAlgHom ↔ e x * e a ∈ I.map e.toAlgHom
  rw [he,← map_mul,he]
  rfl

variable (F R) in
theorem cylinder_residual (I : Ideal D) (x : D) :
    residual (cylinder F R I) (includeRight x) = cylinder F R (residual I x) := by
  let e := Algebra.TensorProduct.comm F D R
  have he : e.toAlgHom.comp includeLeft = (includeRight : D →ₐ[F] R ⊗[F] D) :=
    AlgHom.ext fun a => comm_tmul F a 1
  let i := (includeLeft : D →ₐ[F] D ⊗[F] R)
  have hr : residual (I.map i) (i x) = (residual I x).map i :=
    residual_free (A := D ⊗[F] R) I x
  have hh := congrArg (Ideal.map e.toAlgHom) hr
  have hx : e (i x) = includeRight x := DFunLike.congr_fun he x
  rw [image_residual_equiv,Ideal.map_mapₐ,Ideal.map_mapₐ,he,hx] at hh
  exact hh

variable (F R) in
theorem right_regular {a : A} (h : ∀ x, a*x = 0 → x = 0) :
    ∀ x : R ⊗[F] A, includeRight a * x = 0 → x = 0 := by
  have hr : residual (⊥ : Ideal A) a = ⊥ := bot_unique fun x hx => h x hx
  have he := cylinder_residual F R ⊥ a
  rw [hr,cylinder,Ideal.map_bot] at he
  exact fun _ hx => he.le hx

variable (R) in
theorem cylinder_generated_over {r : D →ₐ[F] A} {t : A} (hg : Generated F r t) :
    Generated F (Algebra.TensorProduct.map (AlgHom.id F R) r) (includeRight t) := by
  intro U ht h y
  have hl (a : R) : a ⊗ₜ[F] (1 : A) ∈ U := by
    have hh := h (a ⊗ₜ[F] (1 : D))
    rwa [map_tmul,map_one,AlgHom.id_apply] at hh
  have hr (b : A) : (1 : R) ⊗ₜ[F] b ∈ U := by
    apply hg (U.comap (includeRight : A →ₐ[F] R ⊗[F] A)) ht
    intro d
    have hh := h ((1 : R) ⊗ₜ[F] d)
    rw [map_tmul,map_one] at hh
    exact hh
  induction y using _root_.TensorProduct.inductionOn with
  | add x y hx hy => exact U.add_mem hx hy
  | tmul a b =>
    have hm := U.mul_mem (hl a) (hr b)
    rwa [tmul_mul_tmul,mul_one,one_mul] at hm

variable (R) in
theorem cylinder_face_eq {r : D →ₐ[F] A} {t : A} {c : F} {I : Ideal D}
    (e : EndAt r t c I) :
    Equation (Algebra.TensorProduct.map (AlgHom.id F R) r) (includeRight t) c (cylinder F R I) := by
  let v := Algebra.TensorProduct.map (AlgHom.id F R) r
  let q := Ideal.Quotient.mkₐ F (cylinder F R I)
  obtain ⟨l,hl,he⟩ := e.eqn.lift e.onto (q.comp includeRight) (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let f := Algebra.TensorProduct.lift (q.comp includeLeft) l (fun _ _ => Commute.all _ _)
  have hf : f.comp includeRight = l := lift_comp_includeRight' _ _ _
  have hv : f.comp v = q := by
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc,map_comp_includeLeft,AlgHom.comp_id]
      exact lift_comp_includeLeft _ _ _
    change (f.comp v).comp includeRight = q.comp includeRight
    rw [AlgHom.comp_assoc,map_comp_includeRight,← AlgHom.comp_assoc,hf,he]
  refine recognize ?_ f ?_ hv
  · intro C _ _ p hp
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨a,ha⟩ := (e.ker x).mp hx
    change ((p.comp v).comp includeRight) x = 0
    rw [AlgHom.comp_assoc,map_comp_includeRight]
    change p (includeRight (r x)) = 0
    rw [ha,map_mul,map_delta,map_mul,hp,zero_mul]
  rw [← map_delta]
  exact (DFunLike.congr_fun hf _).trans hl

variable (R) in
theorem cylinder_joined {I J : Ideal D} (h : Joined F I J) :
    Joined F (cylinder F R I) (cylinder F R J) := by
  obtain ⟨A,_,_,r,t,hg,h₀,h₁⟩ := h
  have hv := cylinder_generated_over R (r := r) hg
  refine ⟨_,inferInstance,inferInstance,Algebra.TensorProduct.map (AlgHom.id F R) r,
    includeRight t,hv,⟨?_,cylinder_face_eq R h₀,ring_onto hv _⟩,
      ⟨?_,cylinder_face_eq R h₁,ring_onto hv _⟩⟩
  · rw [← map_delta]
    exact right_regular F R h₀.regular
  rw [← map_delta]
  exact right_regular F R h₁.regular

#print axioms cylinder_joined

variable (F R) in
/-- The cylinder quotient is the product with the actual quotient D/I. -/
def cylinderQuot (I : Ideal D) :
    ((R ⊗[F] D) ⧸ cylinder F R I) ≃ₐ[F] (R ⊗[F] (D ⧸ I)) := by
  let q := Ideal.Quotient.mkₐ F (cylinder F R I)
  let p := Ideal.Quotient.mkₐ F I
  let v := Algebra.TensorProduct.map (AlgHom.id F R) p
  have hk : cylinder F R I ≤ RingHom.ker v := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v (1 ⊗ₜ[F] a) = 0
    unfold v
    rw [map_tmul,show p a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      _root_.TensorProduct.tmul_zero]
  let g := Ideal.Quotient.liftₐ _ v hk
  let u := Ideal.Quotient.liftₐ I (q.comp includeRight) (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  let f := Algebra.TensorProduct.lift (q.comp includeLeft) u (fun _ _ => Commute.all _ _)
  have he : f.comp v = q := by
    unfold v
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc,map_comp_includeLeft,AlgHom.comp_id]
      exact lift_comp_includeLeft _ _ _
    change (f.comp _).comp includeRight = q.comp includeRight
    rw [AlgHom.comp_assoc,map_comp_includeRight,← AlgHom.comp_assoc]
    exact congrArg (fun a => a.comp p) (show f.comp includeRight = u from
      lift_comp_includeRight' _ _ _)
  have hv : Function.Surjective v := Algebra.TensorProduct.map_surjective _ _
    Function.surjective_id (Ideal.Quotient.mkₐ_surjective F _)
  refine AlgEquiv.ofAlgHom g f ?_ ?_
  · apply AlgHom.ext
    intro a
    obtain ⟨x,rfl⟩ := hv a
    change g ((f.comp v) x) = v x
    rw [he]
    rfl
  apply AlgHom.ext
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective F _ a
  exact DFunLike.congr_fun he x

attribute [local instance] tensor_finiteType

variable [IsDomain R] [Algebra.FiniteType F R] [Algebra.FiniteType F D]

theorem finite_product_le [Module.Finite F D] :
    trdeg F (R ⊗[F] D) ≤ trdeg F R := by
  let V := R ⊗[F] D
  rcases subsingleton_or_nontrivial V with hs|hs
  · have hi : ¬ Function.Injective (algebraMap F V) := fun h => zero_ne_one (h (Subsingleton.elim _ _))
    rw [trdeg_eq_zero_of_not_injective hi]
    exact zero_le
  obtain ⟨P,hp,ha,hd⟩ := top_component (A := V) F
  let q := Ideal.Quotient.mkₐ F P
  let i := (includeLeft : R →ₐ[F] V)
  have hi : Function.Injective (q.comp i) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a hz
    by_contra he
    have hm (x : V) : i a * x = 0 → x = 0 := by
      change algebraMap R V a * x = 0 → x = 0
      rw [← Algebra.smul_def,smul_eq_zero]
      exact fun h => h.resolve_left he
    exact ha (i a) (mem_nonZeroDivisors_iff.mpr ⟨hm,fun x h => hm x (by rwa [mul_comm])⟩)
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hf : (q.comp i).toRingHom.Finite := by
    have hv : i.toRingHom.Finite := RingHom.finite_algebraMap.mpr
      (inferInstance : Module.Finite R V)
    exact (RingHom.Finite.of_surjective q.toRingHom (Ideal.Quotient.mkₐ_surjective F P)).comp hv
  exact hd.trans (trdeg_finite (q.comp i) hi hf).le

theorem cylinder_bound (hd : trdeg F (R ⊗[F] D) = trdeg F R + 3) (hd' : trdeg F D = 3)
    {I : Ideal D} (hi : (codimThree F D).bound I) :
    (codimThree F (R ⊗[F] D)).bound (cylinder F R I) := by
  rw [codim_zero hd'] at hi
  let _ : Module.Finite F (D ⧸ I) := hi
  right
  rw [hd,(cylinderQuot F R I).trdeg_eq]
  exact add_le_add_left finite_product_le _

theorem flat_map (hd : trdeg F (R ⊗[F] D) = trdeg F R + 3) (hd' : trdeg F D = 3) :
    ∃ φ : OrdinaryChow F D →ₗ[ℤ] OrdinaryChow F (R ⊗[F] D),
      ∀ I h, φ (schemeClass F I h) =
        schemeClass F (cylinder F R I) (cylinder_bound hd hd' h) := by
  apply ordinary_descend
  · intro I h l
    rw [codim_zero hd'] at l
    change I = ⊤ at l
    apply scheme_lower
    left
    rw [l,cylinder,Ideal.map_top]
  · intro I x h g f
    exact scheme_split (includeRight x) (cylinder_residual F R I x) (cut_map _ _ _) _ _ _
  intro I J h g e
  exact scheme_joined (cylinder_joined R e) _ _

#print axioms cylinderQuot
#print axioms flat_map

end Flat

/-!
## An explicit contraction to a general section

Extra copies of the affine coordinates keep all coefficients available at
the constant end of the path. The intersection calculation at the opposite
end is a split retraction.
-/

section Contraction

open Algebra.TensorProduct PhaseTwo.Parity Polynomial
open scoped TensorProduct

variable {ι D : Type} [CommRing D] [Algebra F D]

theorem vector_line (u v : MvPolynomial ι F →ₐ[F] B) :
    ∃ γ : MvPolynomial ι F →ₐ[F] B[X],
      (evaluate F (0 : B)).comp γ = u ∧ (evaluate F (1 : B)).comp γ = v := by
  let γ : MvPolynomial ι F →ₐ[F] B[X] := MvPolynomial.aeval fun j =>
    (1-X)*C (u (MvPolynomial.X j)) + X*C (v (MvPolynomial.X j))
  refine ⟨γ,?_,?_⟩
  · apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,show γ = MvPolynomial.aeval _ from rfl,MvPolynomial.aeval_X,
      evaluate_apply,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,
      eval_mul,eval_X,eval_C,sub_zero,one_mul,zero_mul,add_zero]
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply,show γ = MvPolynomial.aeval _ from rfl,MvPolynomial.aeval_X,
    evaluate_apply,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,
    eval_mul,eval_X,eval_C,sub_self,zero_mul,one_mul,zero_add]

variable (F ι) in
def vectorPaths [Fintype ι] [Infinite F] : Paths F (MvPolynomial ι F) where
  points := Set.univ
  dense p hp := by
    by_contra! h
    exact hp (CharTwo.Highest.mvPolynomial_eq_zero_of_aeval p
      (fun v => h (MvPolynomial.aeval v) (Set.mem_univ _)))
  connect z _ w _ := vector_line z w

variable (F R D) in
def extraCoordinates : R ⊗[F] D →ₐ[F] R ⊗[F] (R ⊗[F] D) :=
  Algebra.TensorProduct.map (AlgHom.id F R) includeRight

theorem contract_at_vector (z : R →ₐ[F] F) :
    (atVector (R ⊗[F] D) z).comp (extraCoordinates F R D) =
      (includeRight : D →ₐ[F] R ⊗[F] D).comp (atVector D z) := by
  unfold extraCoordinates
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc,map_comp_includeLeft,AlgHom.comp_id,vector_left,AlgHom.comp_assoc,
      vector_left]
    apply AlgHom.ext
    intro x
    exact (AlgHom.commutes (includeRight : D →ₐ[F] R ⊗[F] D) (z x)).symm
  change ((atVector _ z).comp _).comp includeRight =
    ((includeRight : D →ₐ[F] R ⊗[F] D).comp (atVector D z)).comp includeRight
  rw [AlgHom.comp_assoc,map_comp_includeRight,← AlgHom.comp_assoc,vector_right,AlgHom.id_comp,
    AlgHom.comp_assoc,vector_right,AlgHom.comp_id]

theorem contract_at_diagonal :
    (graphMap (includeLeft : R →ₐ[F] R ⊗[F] D)).comp (extraCoordinates F R D) =
      AlgHom.id F (R ⊗[F] D) := by
  unfold extraCoordinates
  apply Algebra.TensorProduct.ext
  · rw [AlgHom.comp_assoc,map_comp_includeLeft,AlgHom.comp_id,graph_left,AlgHom.id_comp]
  change ((graphMap (includeLeft : R →ₐ[F] R ⊗[F] D)).comp _).comp includeRight =
    (AlgHom.id F (R ⊗[F] D)).comp includeRight
  rw [AlgHom.comp_assoc,map_comp_includeRight,← AlgHom.comp_assoc,graph_right,AlgHom.id_comp]

theorem contract_joined [IsDomain (R ⊗[F] D)] (I : Ideal (R ⊗[F] D)) (z : R →ₐ[F] F)
    (ht : let f := atVector (R ⊗[F] D) z
          let L := I.map (extraCoordinates F R D)
          RingHom.ker f ⊓ L = RingHom.ker f * L)
    (γ : R →ₐ[F] (R ⊗[F] D)[X])
    (h0 : (evaluate F (0 : R ⊗[F] D)).comp γ = (Algebra.ofId F _).comp z)
    (h1 : (evaluate F (1 : R ⊗[F] D)).comp γ = includeLeft) :
    Joined F (cylinder F R (I.map (atVector D z))) I := by
  let j := extraCoordinates F R D
  let v := graphMap (includeLeft : R →ₐ[F] R ⊗[F] D)
  have hv (a) : v (j a) = a := DFunLike.congr_fun contract_at_diagonal a
  have he := parameter_joined (pathGraph γ) (fun d => ⟨_,pathGraph_right _ d⟩)
    (I.map j) (atVector _ z) v (by rw [eval_pathGraph,h0]; rfl)
    (by rw [eval_pathGraph,h1]) ht (split_intersection j v j hv (fun a => congrArg j (hv a)) I)
  unfold j v at he
  rw [Ideal.map_mapₐ,Ideal.map_mapₐ,contract_at_vector,contract_at_diagonal,
    ← Ideal.map_mapₐ,show I.map (AlgHom.id F _) = I from Ideal.map_id I] at he
  exact he

attribute [local instance] tensor_finiteType

/-- Every cycle in the bundle is rationally equivalent to the cylinder of
its scheme fiber over a general vector. -/
theorem contract_usually [Fintype ι] [Infinite F] [Algebra.FiniteType F D]
    [IsDomain ((MvPolynomial ι F) ⊗[F] D)] (I : Ideal (MvPolynomial ι F ⊗[F] D)) :
    Usually (vectorPaths F ι) fun z =>
      Joined F (cylinder F (MvPolynomial ι F) (I.map (atVector D z))) I := by
  obtain ⟨s,hs,h⟩ := vector_transverse (S := vectorPaths F ι)
    (I.map (extraCoordinates F (MvPolynomial ι F) D))
  refine ⟨s,hs,?_⟩
  intro z hz hsz
  obtain ⟨γ,h₀,h₁⟩ := vector_line ((Algebra.ofId F (MvPolynomial ι F ⊗[F] D)).comp z) includeLeft
  exact contract_joined I z (h z hz hsz) γ h₀ h₁

#print axioms contract_usually

open AffineDivisor

variable [Algebra.FiniteType F R] [Algebra.FiniteType F D]

/-- This tests flat pullback on the actual cycles of all closed subschemes. -/
def IsProjection (e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (R ⊗[F] D)) : Prop :=
  ∀ I h, ∃ g, e (schemeClass F I h) = schemeClass F (cylinder F R I) g

theorem projection_unique {e e' : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (R ⊗[F] D)}
    (h : IsProjection e) (h' : IsProjection e') : e = e' := by
  have hm : e.toLinearMap = e'.toLinearMap := by
    apply ext_primes
    intro P
    rw [← scheme_prime]
    obtain ⟨_,he⟩ := h P.val (Or.inr P.property.2.le)
    obtain ⟨_,he'⟩ := h' P.val (Or.inr P.property.2.le)
    exact he.trans he'.symm
  exact LinearEquiv.toLinearMap_injective hm

omit [Algebra.FiniteType F R] [Algebra.FiniteType F D] in
theorem cylinder_vector (I : Ideal D) (z : R →ₐ[F] F) :
    (cylinder F R I).map (atVector D z) = I := by
  rw [cylinder,Ideal.map_mapₐ,vector_right]
  exact Ideal.map_id I

/-- The vector-bundle isomorphism, with the inverse evaluated by
scheme-theoretic sections on an open that may depend on the cycle. -/
theorem bundle_iso [Fintype ι] [Infinite F] [IsDomain D]
    [IsDomain ((MvPolynomial ι F) ⊗[F] D)]
    (hd : trdeg F (MvPolynomial ι F ⊗[F] D) = trdeg F (MvPolynomial ι F) + 3)
    (hd' : trdeg F D = 3) :
    ∃ e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (MvPolynomial ι F ⊗[F] D),
      IsProjection e ∧ ∀ I h, SectionValue (vectorPaths F ι) I (e.symm (schemeClass F I h)) := by
  obtain ⟨φ,hφ⟩ := flat_map hd hd'
  obtain ⟨ψ,hψ⟩ := section_map (vectorPaths F ι) hd hd'
  have h₁ : ψ.comp φ = LinearMap.id := by
    apply ext_primes
    intro P
    have h : (codimThree F D).bound P.val := Or.inr P.property.2.le
    rw [← scheme_prime,LinearMap.comp_apply,LinearMap.id_apply]
    erw [hφ P.val h]
    obtain ⟨z,_,_,he⟩ := Usually.get (hψ _ (cylinder_bound hd hd' h))
    exact he.trans (scheme_congr (cylinder_vector _ z) _ _)
  have h₂ : φ.comp ψ = LinearMap.id := by
    apply ext_primes
    intro P
    have h : (codimThree F (MvPolynomial ι F ⊗[F] D)).bound P.val := Or.inr P.property.2.le
    rw [← scheme_prime,LinearMap.comp_apply,LinearMap.id_apply]
    obtain ⟨z,_,⟨_,he⟩,hj⟩ := (Usually.both (hψ P.val h) (contract_usually P.val)).get
    rw [he,hφ]
    exact scheme_joined hj _ _
  exact ⟨LinearEquiv.ofLinearMap φ ψ h₂ h₁,fun I h => ⟨_,hφ I h⟩,hψ⟩

#print axioms bundle_iso
#print axioms projection_unique

end Contraction

/-!
## The dimension bound on the cone of every prime

No proper-intersection hypothesis occurs. The coordinate lifts isolate the
identity, which bounds the dimension by the number of Lie coordinates.
For the cone we use the Rees subring and the loss of a parameter.
-/

section ConeDimension

open CharTwo CharTwo.AffineGroup CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct

theorem maximal_from_square [IsNoetherianRing R] {m P : Ideal R} [m.IsMaximal] [P.IsPrime]
    (h : P < m) (hk : ∀ a ∈ m, ∃ b ∈ P, a - b ∈ m^2) : False := by
  let q := Ideal.Quotient.mk P
  let J := m.map q
  have he : J ≤ J * J := by
    rw [← sq,show J = m.map q from rfl,← Ideal.map_pow]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    obtain ⟨b,hb,hab⟩ := hk a ha
    change q a ∈ (m^2).map q
    have ee : q (a-b) = q a := by
      rw [map_sub,show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,sub_zero]
    exact ee ▸ Ideal.mem_map_of_mem q hab
  obtain ⟨u,hu,he'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul J J
    (Ideal.fg_of_isNoetherianRing J) he
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (m : Set R) ⊆ P from h.not_ge)
  have hn : q x ≠ 0 := fun hz => hx' (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have heq : u * q x = q x := he' (q x) (Ideal.mem_map_of_mem q hx)
  have hu1 : u = 1 := mul_right_cancel₀ hn (heq.trans (one_mul _).symm)
  obtain ⟨b,hb,hb'⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hu
  have hv : b - 1 ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (show q _ = 0 by
    rw [map_sub,hb',hu1,map_one,sub_self])
  exact (Ideal.IsMaximal.ne_top ‹m.IsMaximal›) ((Ideal.eq_top_iff_one m).mpr
    (by simpa only [sub_sub_cancel] using m.sub_mem hb (h.le hv)))

/-- None of the tangent coordinates may be omitted from the height argument
by an assumption on a pre-existing dimension comparison. -/
theorem dim_le_tangent [IsDomain R] [Algebra.FiniteType F R] [CharP F 2] (G : AffineGroup F R) :
    trdeg F R ≤ trdeg F G.Q := by
  let _ := Algebra.FiniteType.isNoetherianRing F R
  let _ : G.m.IsMaximal := RingHom.ker_isMaximal_of_surjective G.ε
    (fun c => ⟨algebraMap F R c,G.ε.commutes c⟩)
  let l := (Finset.univ : Finset G.Index).toList.map G.coordLift
  have h : Isolated G.m l := by
    constructor
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact G.coordLift_mem i
    intro P hp hm he
    apply maximal_from_square hm
    intro a ha
    let b := ∑ i, G.jetCovector a (G.lieBasis i) • G.coordLift i
    have hb : b ∈ P := Ideal.sum_mem _ fun i _ =>
      Submodule.smul_mem (P.restrictScalars F) _
        (he _ (List.mem_map.mpr ⟨i,by simp,rfl⟩))
    refine ⟨b,hb,?_⟩
    have hv : G.linearSymbol a = G.linearSymbol b := by
      rw [← G.fromPolynomial_linear,G.linearJet_apply,Restricted.linear,map_sum]
      unfold b
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul,G.fromPolynomial_X,MvPolynomial.C_eq_algebraMap,AlgHom.commutes,
        mul_comm,← Algebra.smul_def,map_smul]
      rfl
    have hz := (G.linearSymbol_eq_zero_iff (a-b)).mp (by rw [map_sub,hv,sub_self])
    rwa [G.centered_eq (G.m.sub_mem ha (hm.le hb))] at hz
  have hh := local_bound F h
  rw [MvPolynomial.trdeg_of_isDomain]
  simpa [l] using hh

open Polynomial

theorem gr_zero_ideal_onto (F : Type) [Field F] [Algebra F A] :
    Function.Surjective (grZero F (⊥ : Ideal A)) := by
  intro u
  induction u using gr_induction _ with
  | zero => exact ⟨0,map_zero _⟩
  | add v w hv hw =>
    obtain ⟨x,rfl⟩ := hv
    obtain ⟨y,rfl⟩ := hw
    exact ⟨x+y,map_add _ _ _⟩
  | hom n a ha =>
    cases n with
    | zero => exact ⟨a,rfl⟩
    | succ n =>
      rw [adic,pow_succ,Ideal.mul_bot,Ideal.mem_bot] at ha
      subst a
      exact ⟨0,(map_zero _).trans (term_zero _ _ _).symm⟩

/-- The estimate needs finite type only for the original ring and the cone. -/
theorem cone_trdeg_le [IsDomain A] [Algebra.FiniteType F A] (J : Ideal A)
    [Algebra.FiniteType F (Gr (adic J))] : trdeg F (Gr (adic J)) ≤ trdeg F A := by
  rcases eq_or_ne J ⊥ with rfl|hj
  · exact trdeg_le_of_surjective _ (gr_zero_ideal_onto F)
  rcases subsingleton_or_nontrivial (Gr (adic J)) with hs|hs
  · have hi : ¬ Function.Injective (algebraMap F (Gr (adic J))) := fun h =>
      zero_ne_one (h (Subsingleton.elim _ _))
    rw [trdeg_eq_zero_of_not_injective hi]
    exact zero_le
  let W := adic J
  let c : F →+* rees W := (algebraMap F A[X]).codRestrict (rees W) (by
    intro a
    change C (algebraMap F A a) ∈ rees W
    rw [← monomial_zero_left]
    exact (mono W 0 _ (mem_zero W _)).property)
  let _ := c.toAlgebra
  let i : rees W →ₐ[F] A[X] := { (rees W).subtype with commutes' := fun _ => rfl }
  let q : rees W →ₐ[F] Gr W := { grMk W with
    commutes' := fun a => by
      rw [gr_algebraMap,term]
      apply congrArg (grMk W)
      apply Subtype.ext
      exact (monomial_zero_left (a := algebraMap F A a)).symm }
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
  have hv : ¬ Function.Injective q := by
    intro hi
    have hv : q (mono W 0 a (mem_zero W a)) = q 0 := by
      rw [map_zero]
      apply (term_eq_zero_iff _ _).mpr
      change a ∈ J^1
      rwa [pow_one]
    have he := congrArg (fun p : rees W => p.val.coeff 0) (hi hv)
    change (monomial 0 a).coeff 0 = (0 : A[X]).coeff 0 at he
    rw [coeff_monomial_same,coeff_zero] at he
    exact hne he
  have ht := (dimension_drop q (grMk_surjective W) hv).trans_le
    (trdeg_le_of_injective i Subtype.val_injective)
  rw [← trdeg_add_eq F A (A := A[X]),Polynomial.trdeg_of_isDomain] at ht
  obtain ⟨n,hn⟩ := lt_aleph0.mp (show trdeg F A < ℵ₀ from trdeg_lt_aleph0_of_finiteType)
  rw [hn] at ht ⊢
  exact Cardinal.lt_natCast_add_one_iff.mp ht

#print axioms dim_le_tangent
#print axioms cone_trdeg_le

/-- The tangent-space dimension really is the number used to grade the cycles. -/
theorem tangent_dimension [IsDomain R] [Algebra.FiniteType F R] [CharP F 2]
    (G : AffineGroup F R) (s : G.Smooth) : trdeg F G.Q = trdeg F R := by
  have e := G.adicIso s
  have ht : Algebra.FiniteType F G.Adic :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  exact le_antisymm (e.trdeg_eq.ge.trans (cone_trdeg_le G.m)) (dim_le_tangent G)

#print axioms tangent_dimension

end ConeDimension

/-!
## The graph construction on every prime generator

Use the actual cone in the ambient bundle, with the ordinary scheme cycle
there, followed by inverse flat pullback. No translates enter this formula.
-/

section AllCones

open CharTwo CharTwo.AffineGroup CharTwo.Symbol PhaseTwo.Orbit Algebra.TensorProduct
open AffineDivisor
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}

variable (F D) in
def cycleProduct (P : Ideal R) :
    ((R ⊗[F] D) ⧸ productIdeal F D P) ≃ₐ[F] ((R ⧸ P) ⊗[F] D) := by
  let e := Algebra.TensorProduct.comm F R D
  have he : e.toAlgHom.comp includeLeft = (includeRight : R →ₐ[F] D ⊗[F] R) :=
    AlgHom.ext fun a => comm_tmul F a 1
  have hp : (productIdeal F D P).map e.toAlgHom = cylinder F D P := by
    rw [productIdeal,Ideal.map_mapₐ,he,cylinder]
  exact (Ideal.quotientEquivAlg _ _ e hp.symm).trans
    ((cylinderQuot F D P).trans (Algebra.TensorProduct.comm F D (R ⧸ P)))

/-- The domain and dimension statements in the release's product theorem. -/
def IntegralThree (F D : Type) [Field F] [CommRing D] [Algebra F D] : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra F A] [IsDomain A],
    IsDomain (A ⊗[F] D) ∧ trdeg F (A ⊗[F] D) = trdeg F A + 3

theorem IntegralThree.upper [Algebra.FiniteType F D] (hd : IntegralThree F D) :
    Motion.DimensionThree F D :=
  fun B _ _ _ => product_upper (A := B) (fun C _ _ _ => (hd C).2)

theorem cycle_product_domain (hd : IntegralThree F D) (P : Component F R) :
    IsDomain ((R ⊗[F] D) ⧸ productIdeal F D P.val) ∧
      trdeg F ((R ⊗[F] D) ⧸ productIdeal F D P.val) = trdeg F R := by
  let _ := P.property.1
  let e := cycleProduct F D P.val
  obtain ⟨hi,he⟩ := hd (R ⧸ P.val)
  exact ⟨Function.Injective.isDomain e e.injective,e.trdeg_eq.trans (he.trans P.property.2)⟩

attribute [local instance] tensor_finiteType

variable [CharP F 2] [Algebra.FiniteType F R] [IsDomain R] [Algebra.FiniteType F D]

omit [IsDomain R] in
theorem prime_cone_dim (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    (P : Ideal R) [P.IsPrime] :
    trdeg F ((G.Q ⊗[F] D) ⧸ inBundle x s P) ≤ trdeg F (R ⧸ P) + 3 := by
  let L := productIdeal F D P
  let J := (graphIdeal x.eval).map (Ideal.Quotient.mkₐ F L).toRingHom
  let c : G.Q ⊗[F] D →ₐ[F] Gr (adic J) :=
    (coneMap F (graphIdeal x.eval) L).comp (normalCoordinates x s).toAlgHom
  have hc : Function.Surjective c := (gradedQuot_surj (graphIdeal x.eval)
    (Ideal.Quotient.mkₐ_surjective F L)).comp (normalCoordinates x s).surjective
  let _ := Algebra.FiniteType.of_surjective c hc
  let e := cycleProduct F D P
  obtain ⟨hi,he⟩ := hd (R ⧸ P)
  let _ := Function.Injective.isDomain e e.injective
  have hh : trdeg F ((G.Q ⊗[F] D) ⧸ inBundle x s P) = trdeg F (Gr (adic J)) :=
    (Ideal.quotientKerAlgEquivOfSurjective hc).trdeg_eq
  rw [hh]
  exact (cone_trdeg_le J).trans (e.trdeg_eq.trans he).le

/-- The image of the cone in the graph bundle has a well-defined cycle of
codimension three, whether or not the original intersection was proper. -/
theorem cone_bound (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    (P : Component F R) : (codimThree F (G.Q ⊗[F] D)).bound (inBundle x s P.val) := by
  have he := prime_cone_dim hd x s P.val
  rw [P.property.2] at he
  right
  rw [(hd G.Q).2,tangent_dimension G s]
  exact add_le_add_left he _

/-- The specialization and inverse-bundle formula on each prime. The only
inputs are a smooth group, the map, a dimension proof and the bundle equivalence. -/
def coneClass (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    (e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D)) (P : Component F R) :
    OrdinaryChow F D :=
  e.symm (schemeClass F (inBundle x s P.val) (cone_bound hd x s P))

theorem coneClass_full (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    {e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D)} (he : IsProjection e)
    (P : Component F R) (hc : GraphCone x.eval P.val)
    (hb : (codimThree F D).bound (P.val.map x.eval)) :
    coneClass hd x s e P = schemeClass F (P.val.map x.eval) hb := by
  obtain ⟨g,hg⟩ := he _ hb
  apply e.injective
  unfold coneClass
  rw [LinearEquiv.apply_symm_apply,hg]
  exact scheme_congr ((cone_is_bundle x s P.val).mp hc) _ _

/-- Agreement on the generators tested by the fixed graph follows from
the actual formula, using the verified projection isomorphism. -/
theorem cone_test_iff (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    {e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D)} (he : IsProjection e)
    (φ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D) :
    GraphRule x.eval φ ↔ ∀ P : Component F R, GraphCone x.eval P.val →
      (codimThree F D).bound (P.val.map x.eval) →
        φ (primeClass P) = coneClass hd x s e P := by
  constructor
  · intro h P hc hb
    rw [coneClass_full hd x s he P hc hb]
    exact h P ((fullCone_iff_bijective (F := F) _ _).mp hc) hb
  intro h P hc hb
  have hg : GraphCone x.eval P.val := (fullCone_iff_bijective (F := F) _ _).mpr hc
  exact (h P hg hb).trans (coneClass_full hd x s he P hg hb)

#print axioms IntegralThree.upper
#print axioms cycle_product_domain
#print axioms cone_bound
#print axioms cone_test_iff

end AllCones

/-!
## Divided equations for a one-parameter specialization of a normal cone

If an equation of order n along J restricts to Xⁿ p on the path, retain p.
We track these divisions together with their initial forms in gr_J. This
works for sums of different degrees and does not require a Gröbner basis.
-/

section Divided

open CharTwo CharTwo.Symbol PhaseTwo.Orbit PhaseTwo.Parity Polynomial
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]
  {J L : Ideal A} {q : A →ₐ[F] D[X]} {v : Gr (adic J) →ₐ[F] D}

/-- The path determines v by its first non-forced coefficients. -/
def HasDirection (J : Ideal A) (q : A →ₐ[F] D[X]) (v : Gr (adic J) →ₐ[F] D) : Prop :=
  ∀ (n : ℕ) (a : A) (ha : a ∈ adic J n),
    ∃ p : D[X], q a = X^n * p ∧ p.eval 0 = v (term (adic J) n a ha)

/-- Pairs of an initial form and a divided equation, closed under finite sums. -/
inductive Paired (J L : Ideal A) (q : A →ₐ[F] D[X]) : Gr (adic J) → D[X] → Prop
  | hom {n : ℕ} {a : A} (ha : a ∈ adic J n) (hl : a ∈ L) {p : D[X]}
      (hp : q a = X^n * p) : Paired J L q (term (adic J) n a ha) p
  | add {u w : Gr (adic J)} {p r : D[X]} (h : Paired J L q u p) (g : Paired J L q w r) :
      Paired J L q (u+w) (p+r)

/-- The ideal generated by all the divided equations. -/
def divided (J L : Ideal A) (q : A →ₐ[F] D[X]) : Ideal D[X] :=
  Ideal.span {p | ∃ u, Paired J L q u p}

variable {u w : Gr (adic J)} {p r : D[X]}

theorem Paired.mem (h : Paired J L q u p) : p ∈ divided J L q :=
  Ideal.subset_span ⟨u,h⟩

theorem paired_zero : Paired J L q 0 0 := by
  have h := Paired.hom (q := q) (mem_zero (adic J) 0) L.zero_mem
    (p := 0) (by rw [map_zero,mul_zero])
  rwa [term_zero] at h

theorem Paired.neg (h : Paired J L q u p) : Paired J L q (-u) (-p) := by
  induction h with
  | @hom n a ha hl p hp =>
    have he : term (adic J) n (-a) ((adic J n).neg_mem ha) =
        -term (adic J) n a ha := by
      apply eq_neg_of_add_eq_zero_left
      rw [term_add,term_eq_zero_iff,neg_add_cancel]
      exact Ideal.zero_mem _
    rw [← he]
    exact .hom _ (L.neg_mem hl) (by rw [map_neg,hp,mul_neg])
  | add _ _ h g =>
    rw [neg_add,neg_add]
    exact h.add g

theorem Paired.mul (h : Paired J ⊤ q u p) (g : Paired J L q w r) :
    Paired J L q (u*w) (p*r) := by
  induction h with
  | @hom n a ha _ p hp =>
    induction g with
    | @hom m b hb hl r hr =>
      rw [term_mul]
      exact .hom _ (L.mul_mem_left _ hl) (by rw [map_mul,hp,hr,pow_add];ring)
    | add _ _ f g =>
      rw [mul_add,mul_add]
      exact f.add g
  | add _ _ f g =>
    rw [add_mul,add_mul]
    exact f.add g

theorem Paired.eval_zero [IsDomain D] (h : Paired J L q u p) (hv : HasDirection J q v) :
    p.eval 0 = v u := by
  induction h with
  | @hom n a ha _ p hp =>
    obtain ⟨r,hr,he⟩ := hv n a ha
    obtain rfl := mul_left_cancel₀ (pow_ne_zero n X_ne_zero) (hp.symm.trans hr)
    exact he
  | add _ _ f g => rw [eval_add,f,g,map_add]

theorem Paired.in_cone (h : Paired J L q u p) : u ∈ RingHom.ker (coneMap F J L) := by
  induction h with
  | @hom n a ha hl p hp =>
    rw [RingHom.mem_ker,coneMap,gradedQuot_term,term_eq_zero_iff]
    rw [show (Ideal.Quotient.mkₐ F L) a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hl]
    exact Ideal.zero_mem _
  | add _ _ f g => exact Ideal.add_mem _ f g

/-- Every element of the entire tangent algebra has such a lift if the
equations L are not imposed. -/
theorem paired_any (hv : HasDirection J q v) (u : Gr (adic J)) :
    ∃ p, Paired J ⊤ q u p := by
  induction u using gr_induction _ with
  | zero => exact ⟨0,paired_zero⟩
  | add x y hx hy =>
    obtain ⟨p,hp⟩ := hx
    obtain ⟨r,hr⟩ := hy
    exact ⟨p+r,hp.add hr⟩
  | hom n a ha =>
    obtain ⟨p,hp,_⟩ := hv n a ha
    exact ⟨p,.hom ha Submodule.mem_top hp⟩

theorem paired_cone (hv : HasDirection J q v) (hu : u ∈ RingHom.ker (coneMap F J L)) :
    ∃ p, Paired J L q u p := by
  refine cone_induction (P := fun v => ∃ p, Paired J L q v p) hu ⟨0,paired_zero⟩ ?_ ?_
  · rintro x y ⟨p,hp⟩ ⟨r,hr⟩
    exact ⟨p+r,hp.add hr⟩
  intro n a ha hl
  obtain ⟨p,hp,_⟩ := hv n _ ha
  exact ⟨p,.hom ha hl hp⟩

#print axioms paired_cone
#print axioms Paired.mul

/-- Collect a mixed sum degree by degree. All larger finite sets of degrees
are allowed, so addition uses the union of two sets. -/
theorem Paired.collect (h : Paired J L q u p) :
    ∃ s : Finset ℕ, ∀ t : Finset ℕ, s ⊆ t →
      ∃ f : ℕ → D[X], p = ∑ n ∈ t, f n ∧ ∀ n ∈ t,
        ∃ (a : A) (ha : a ∈ adic J n), a ∈ L ∧ q a = X^n * f n ∧
          proj (adic J) n u = term (adic J) n a ha := by
  induction h with
  | @hom n a ha hl p hp =>
    refine ⟨{n},fun t ht => ⟨fun m => if m = n then p else 0,?_,?_⟩⟩
    · simp only [Finset.sum_ite_eq',ite_eq_left (ht (Finset.mem_singleton_self n))]
    intro m _
    rw [proj_term]
    by_cases he : m = n
    · subst m
      simp only
      exact ⟨a,ha,hl,hp,rfl⟩
    simp only [ite_eq_right he]
    exact ⟨0,Ideal.zero_mem _,Ideal.zero_mem _,by rw [map_zero,mul_zero],(term_zero _ _ _).symm⟩
  | add _ _ h g =>
    obtain ⟨s,hs⟩ := h
    obtain ⟨t,ht⟩ := g
    refine ⟨s ∪ t,?_⟩
    intro l hl
    obtain ⟨f,hf,hf'⟩ := hs l (Finset.subset_union_left.trans hl)
    obtain ⟨g,hg,hg'⟩ := ht l (Finset.subset_union_right.trans hl)
    refine ⟨fun n => f n + g n,by rw [hf,hg,Finset.sum_add_distrib],?_⟩
    intro n hn
    obtain ⟨a,ha,la,ea,va⟩ := hf' n hn
    obtain ⟨b,hb,lb,eb,vb⟩ := hg' n hn
    exact ⟨a+b,Ideal.add_mem _ ha hb,L.add_mem la lb,by rw [map_add,ea,eb,mul_add],
      by rw [map_add,va,vb,term_add]⟩

/-- Cancellation of the initial forms lets one divide once more inside
the generated ideal. This is the key to retaining all scheme lengths. -/
theorem Paired.divide_zero [IsDomain D] (h : Paired J L q 0 p) (hvq : HasDirection J q v) :
    ∃ r ∈ divided J L q, p = X*r := by
  obtain ⟨s,hs⟩ := h.collect
  obtain ⟨f,hf,hf'⟩ := hs s (Finset.Subset.refl s)
  have he (n) (hn : n ∈ s) : ∃ r ∈ divided J L q, f n = X*r := by
    obtain ⟨a,ha,hl,hq,hv⟩ := hf' n hn
    rw [map_zero] at hv
    have ha' := (term_eq_zero_iff _ ha).mp hv.symm
    have hd : X ∣ f n := by
      obtain ⟨r,he,_⟩ := hvq (n+1) a ha'
      rw [hq,pow_succ,mul_assoc] at he
      exact ⟨r,mul_left_cancel₀ (pow_ne_zero n X_ne_zero) he⟩
    obtain ⟨r,hr⟩ := hd
    exact ⟨r,(Paired.hom ha' hl (q := q) (p := r)
      (by rw [hq,hr,pow_succ,mul_assoc])).mem,hr⟩
  choose! r hr hr' using he
  refine ⟨∑ i ∈ s, r i,Ideal.sum_mem _ hr,?_⟩
  rw [hf,Finset.mul_sum]
  exact Finset.sum_congr rfl hr'

#print axioms Paired.divide_zero

/-- Any expression in the divided ideal reduces to a paired expression
modulo the parameter times that same ideal. -/
theorem reduce_divided (hq : ∀ d, ∃ a, q a = C d) (hp : p ∈ divided J L q) :
    ∃ u f, Paired J L q u f ∧ ∃ r ∈ divided J L q, p = f + X*r := by
  change p ∈ Submodule.span D[X] {p | ∃ u, Paired J L q u p} at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u,hu⟩ := hp
    exact ⟨u,p,hu,0,Ideal.zero_mem _,by rw [mul_zero,add_zero]⟩
  | zero => exact ⟨0,0,paired_zero,0,Ideal.zero_mem _,by rw [mul_zero,add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,f,hf,r,hr,rfl⟩ := hx
    obtain ⟨w,g,hg,s,hs,rfl⟩ := hy
    exact ⟨_,_,hf.add hg,r+s,Ideal.add_mem _ hr hs,by rw [mul_add,add_add_add_comm]⟩
  | smul b p _ hp =>
    obtain ⟨u,f,hf,r,hr,rfl⟩ := hp
    obtain ⟨a,ha⟩ := hq (b.eval 0)
    have hc : Paired J ⊤ q (grBase (adic J) a) (C (b.eval 0)) :=
      .hom (mem_zero _ a) Submodule.mem_top (by rw [pow_zero,one_mul,ha])
    obtain ⟨w,hw⟩ := (show X ∣ b - C (b.eval 0) from by
      simpa only [map_zero,sub_zero] using
        (show X - C 0 ∣ b - C (b.eval 0) from X_sub_C_dvd_sub_C_eval))
    refine ⟨_,_,hc.mul hf,w*f+b*r,Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf.mem)
      (Ideal.mul_mem_left _ _ hr),?_⟩
    rw [smul_eq_mul]
    linear_combination hw*f

variable [IsDomain D]

theorem paired_product (hv : HasDirection J q v)
    (hu : u ∈ RingHom.ker v * RingHom.ker (coneMap F J L)) :
    ∃ r ∈ divided J L q, Paired J L q u (X*r) := by
  refine Submodule.mul_induction_on (M := RingHom.ker v)
    (N := RingHom.ker (coneMap F J L)) hu ?_ ?_
  · intro a ha b hb
    obtain ⟨p,hp⟩ := paired_any hv a
    obtain ⟨r,hr⟩ := paired_cone hv hb
    have hh : p.eval 0 = 0 := (hp.eval_zero hv).trans ha
    have he : X ∣ p := by
      simpa only [map_zero,sub_zero] using (dvd_iff_isRoot.mpr (show IsRoot p 0 from hh))
    obtain ⟨s,hs⟩ := he
    have h := hp.mul hr
    rw [hs,mul_assoc] at h
    exact ⟨_,Ideal.mul_mem_left _ _ hr.mem,h⟩
  intro a b ha hb
  obtain ⟨r,hr,hr'⟩ := ha
  obtain ⟨p,hp,hp'⟩ := hb
  exact ⟨r+p,Ideal.add_mem _ hr hp,by rw [mul_add];exact hr'.add hp'⟩

/-- Injectivity of the parameter on the divided family follows from the
first intersection equality on the *cone*, even for excess intersections. -/
theorem divided_regular (hq : ∀ d, ∃ a, q a = C d) (hv : HasDirection J q v)
    (ht : RingHom.ker v ⊓ RingHom.ker (coneMap F J L) =
      RingHom.ker v * RingHom.ker (coneMap F J L)) : RegularOn X (divided J L q) := by
  intro p hp
  obtain ⟨u,f,hf,r,hr,he⟩ := reduce_divided hq hp
  have hu : v u = 0 := by
    have h := congrArg (eval 0) he
    rw [eval_mul,eval_X,zero_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero,hf.eval_zero hv] at h
    exact h.symm
  obtain ⟨s,hs,hg⟩ := paired_product hv (ht ▸ (show u ∈ RingHom.ker v ⊓
    RingHom.ker (coneMap F J L) from ⟨hu,hf.in_cone⟩))
  have hc := hf.add hg.neg
  rw [add_neg_cancel] at hc
  obtain ⟨t,ht',het⟩ := hc.divide_zero hv
  have heq : X*p = X*(t+s+r) := by linear_combination he + het
  rw [mul_left_cancel₀ X_ne_zero heq]
  exact Ideal.add_mem _ (Ideal.add_mem _ ht' hs) hr

#print axioms divided_regular

end Divided

/-!
## The two fibers of the divided family

The special fiber is the scheme cut out by the initial ideal at v.
The fiber over one is the original scheme inverse image at that endpoint.
-/

section Limit

open CharTwo CharTwo.Symbol PhaseTwo.Orbit PhaseTwo.Parity Polynomial
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]
  {J L : Ideal A} {q : A →ₐ[F] D[X]} {v : Gr (adic J) →ₐ[F] D}

theorem map_le_divided (J L : Ideal A) (q : A →ₐ[F] D[X]) : L.map q ≤ divided J L q := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  exact (Paired.hom (q := q) (mem_zero (adic J) a) ha (p := q a)
    (by rw [pow_zero,one_mul])).mem

theorem Paired.clear_power {u : Gr (adic J)} {p : D[X]} (h : Paired J L q u p) :
    ∃ n : ℕ, X^n * p ∈ L.map q := by
  induction h with
  | @hom n a ha hl p hp => exact ⟨n,by rw [← hp];exact Ideal.mem_map_of_mem _ hl⟩
  | @add u w p r _ _ h g =>
    obtain ⟨n,hn⟩ := h
    obtain ⟨m,hm⟩ := g
    refine ⟨n+m,?_⟩
    rw [mul_add,pow_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [mul_comm (X^n),mul_assoc]
      exact Ideal.mul_mem_left _ _ hn
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ hm

theorem divided_clear {p : D[X]} (h : p ∈ divided J L q) :
    ∃ n : ℕ, X^n * p ∈ L.map q := by
  change p ∈ Submodule.span D[X] {p | ∃ u, Paired J L q u p} at h
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨_,he⟩ := hp
    exact he.clear_power
  | zero => exact ⟨0,by rw [mul_zero];exact Ideal.zero_mem _⟩
  | add p r _ _ h g =>
    obtain ⟨n,hn⟩ := h
    obtain ⟨m,hm⟩ := g
    refine ⟨n+m,?_⟩
    rw [mul_add,pow_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [mul_comm (X^n),mul_assoc]
      exact Ideal.mul_mem_left _ _ hn
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ hm
  | smul a p _ h =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,by rw [smul_eq_mul,mul_left_comm];exact Ideal.mul_mem_left _ _ hn⟩

theorem divided_saturated (h : RegularOn X (divided J L q)) (p : D[X]) :
    p ∈ divided J L q ↔ ∃ n : ℕ, X^n * p ∈ L.map q := by
  refine ⟨divided_clear,?_⟩
  rintro ⟨n,hn⟩
  have hm := map_le_divided J L q hn
  clear hn
  induction n with
  | zero => rwa [pow_zero,one_mul] at hm
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hm
    exact ih (h _ hm)

theorem divided_regular_one (h : RegularOn X (divided J L q))
    (h1 : RegularOn (X - C 1) (L.map q)) : RegularOn (X - C 1) (divided J L q) := by
  intro p hp
  obtain ⟨n,hn⟩ := divided_clear hp
  rw [mul_left_comm] at hn
  exact (divided_saturated h p).mpr ⟨n,h1 _ hn⟩

theorem divided_at_one (J L : Ideal A) (q : A →ₐ[F] D[X]) :
    (divided J L q).map (evaluate F (1 : D)) = L.map ((evaluate F (1 : D)).comp q) := by
  rw [← Ideal.map_mapₐ]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono (map_le_divided _ _ _))
  intro p hp
  obtain ⟨n,hn⟩ := divided_clear hp
  have hm := Ideal.mem_map_of_mem (evaluate F (1 : D)) hn
  rw [evaluate_apply,eval_mul,eval_pow,eval_X,one_pow,one_mul] at hm
  change evaluate F (1 : D) p ∈ (L.map q).map (evaluate F (1 : D))
  rwa [evaluate_apply]

variable [IsDomain D]

theorem divided_at_zero (L : Ideal A) (hv : HasDirection J q v) :
    (divided J L q).map (evaluate F (0 : D)) = (RingHom.ker (coneMap F J L)).map v := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro p ⟨u,hp⟩
    change evaluate F (0 : D) p ∈ (RingHom.ker (coneMap F J L)).map v
    rw [evaluate_apply,hp.eval_zero hv]
    exact Ideal.mem_map_of_mem v hp.in_cone
  apply Ideal.map_le_iff_le_comap.mpr
  intro u hu
  obtain ⟨p,hp⟩ := paired_cone hv hu
  have hm := Ideal.mem_map_of_mem (evaluate F (0 : D)) hp.mem
  rw [evaluate_apply,hp.eval_zero hv] at hm
  exact hm

/-- The cone section and the ordinary inverse image lie in a single admissible
affine-line family. There is no dimension condition on the original intersection. -/
theorem cone_limit (hq : ∀ d, ∃ a, q a = C d) (hv : HasDirection J q v)
    (ht : RingHom.ker v ⊓ RingHom.ker (coneMap F J L) =
      RingHom.ker v * RingHom.ker (coneMap F J L))
    {f : A →ₐ[F] D} (he : (evaluate F (1 : D)).comp q = f)
    (h1 : RingHom.ker f ⊓ L = RingHom.ker f * L) :
    Joined F ((RingHom.ker (coneMap F J L)).map v) (L.map f) := by
  let M := divided J L q
  let k := Ideal.Quotient.mkₐ F M
  have hr := divided_regular hq hv ht
  have hs := divided_regular_one hr (parameter_regular q hq L _ f he h1)
  have hr₀ : RegularOn (delta (X : D[X]) (0 : F)) M := by
    rw [delta,map_zero,sub_zero]
    exact hr
  have hr₁ : RegularOn (delta (X : D[X]) (1 : F)) M := by
    rw [delta,map_one,← C_1]
    exact hs
  have h₀ := (cylinder_end (0 : F)).subfamily hr₀
  have h₁ := (cylinder_end (1 : F)).subfamily hr₁
  dsimp only at h₀ h₁
  unfold M at h₀ h₁
  rw [cylinder_section,map_zero,divided_at_zero L hv] at h₀
  rw [cylinder_section,map_one,divided_at_one,he] at h₁
  refine ⟨_,inferInstance,inferInstance,k.comp CAlgHom,k X,?_,h₀,h₁⟩
  intro U hx hu y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective F M y
  exact cylinder_generated (U.comap k) hx hu a

#print axioms divided_saturated
#print axioms cone_limit

end Limit

/-!
## Polynomial paths and the trivialized normal bundle

After the fiberwise translation that straightens the graph, the initial
coefficient map on the normal bundle is exactly a constant section.
-/

section GraphDirection

open CharTwo CharTwo.Symbol PhaseTwo.Orbit PhaseTwo.Parity Polynomial
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D]
  {J L : Ideal A} {q : A →ₐ[F] D[X]} {v : Gr (adic J) →ₐ[F] D}

open CharTwo.AffineGroup Algebra.TensorProduct

/-- Leading coefficients of a path through the center. -/
theorem path_direction (hq : ∀ a ∈ J, (q a).coeff 0 = 0) :
    ∃ v : Gr (adic J) →ₐ[F] D, HasDirection J q v ∧
      ∀ (n : ℕ) (a : A) (ha : a ∈ adic J n), v (term (adic J) n a ha) = (q a).coeff n := by
  have hf : FilteredFamily (adic J) q.toRingHom := adic_filtered hq
  let v : Gr (adic J) →ₐ[F] D := {
    __ := lead hf
    commutes' := fun a => by
      change lead hf (algebraMap F (Gr (adic J)) a) = algebraMap F D a
      rw [gr_algebraMap,lead_term]
      change (q (algebraMap F A a)).coeff 0 = _
      rw [q.commutes]
      exact coeff_C_zero }
  have he (n) (a) (ha : a ∈ adic J n) : v (term (adic J) n a ha) = (q a).coeff n :=
    lead_term hf ha
  refine ⟨v,?_,he⟩
  intro n a ha
  obtain ⟨p,hp⟩ := hf n a ha
  change q a = X^n*p at hp
  refine ⟨p,hp,?_⟩
  rw [he,hp,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]

variable {G : AffineGroup F R}

def movingGraph (x : G.Point D) (γ : R →ₐ[F] F[X]) : R ⊗[F] D →ₐ[F] D[X] :=
  pathGraph (moveAlong (right x) γ)

theorem movingGraph_eval (x : G.Point D) (γ : R →ₐ[F] F[X]) (c : F) :
    (evaluate F (algebraMap F D c)).comp (movingGraph x γ) =
      graphMap ((right x).translated (Motion.atPoint γ c)) := by
  rw [movingGraph,eval_pathGraph,moveAlong_eval]

theorem shear_path (x : G.Point D) (γ : R →ₐ[F] F[X]) (a : R) :
    movingGraph x γ (shear (right x) (a ⊗ₜ[F] 1)) = (aeval (X : D[X])) (γ a) := by
  let q := movingGraph x γ
  let m := right x
  have hl : q.comp includeLeft = moveAlong m γ := lift_comp_includeLeft _ _ (fun _ _ => Commute.all _ _)
  have hr : q.comp includeRight = CAlgHom := lift_comp_includeRight' _ _ (fun _ _ => Commute.all _ _)
  have hv : (q.comp (shear m).toAlgHom).comp includeLeft = (aeval (X : D[X])).comp γ := by
    rw [AlgHom.comp_assoc,shear_left,Motion.projection,m.natural_rev,AlgHom.comp_id,
      hl,hr,moveAlong,m.inverse]
  exact DFunLike.congr_fun hv a

variable [CharP F 2] [Algebra.FiniteType F R]

/-- Point of the tangent affine space represented by the first jet. -/
def tangentPoint (G : AffineGroup F R) (γ : R →ₐ[F] F[X]) : G.Q →ₐ[F] F :=
  MvPolynomial.aeval fun i => (γ (G.coordLift i)).coeff 1

theorem graph_direction (x : G.Point D) (s : G.Smooth) {γ : R →ₐ[F] F[X]}
    (hγ : Motion.atPoint γ 0 = G.ε) :
    ∃ v : Gr (adic (graphIdeal x.eval)) →ₐ[F] D,
      HasDirection (graphIdeal x.eval) (movingGraph x γ) v ∧
      v.comp (normalCoordinates x s).toAlgHom = atVector D (tangentPoint G γ) := by
  have h₀ := movingGraph_eval x γ 0
  rw [map_zero,hγ,right_id] at h₀
  have hq (a : R ⊗[F] D) (ha : a ∈ graphIdeal x.eval) : (movingGraph x γ a).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero,← evaluate_apply (F := F),← AlgHom.comp_apply,h₀]
    exact ha
  obtain ⟨v,hv,he⟩ := path_direction hq
  refine ⟨v,hv,?_⟩
  apply Algebra.TensorProduct.ext
  · rw [vector_left]
    apply MvPolynomial.algHom_ext
    intro i
    have ha : G.coordLift i ∈ adic G.m 1 := by rw [adic,pow_one];exact G.coordLift_mem i
    have hp := normal_tmul x s ha (1 : D)
    have ht : G.adicIso s (term (adic G.m) 1 (G.coordLift i) ha) = MvPolynomial.X i := by
      rw [← G.coordLift_term,G.adicIso_fromPolynomial]
    rw [ht] at hp
    obtain ⟨_,hh⟩ := hp
    change v (normalCoordinates x s (MvPolynomial.X i ⊗ₜ[F] 1)) =
      algebraMap F D (tangentPoint G γ (MvPolynomial.X i))
    rw [hh,he,shear_path,aeval_X_left_eq_map,coeff_map,tangentPoint,MvPolynomial.aeval_X]
  change (v.comp (normalCoordinates x s).toAlgHom).comp includeRight =
    (atVector D (tangentPoint G γ)).comp includeRight
  rw [AlgHom.comp_assoc,normal_over,vector_right]
  apply AlgHom.ext
  intro d
  change v (term (adic (graphIdeal x.eval)) 0 (1 ⊗ₜ[F] d) (mem_zero _ _)) = d
  rw [he,movingGraph,pathGraph_right,coeff_C_zero]

#print axioms graph_direction

omit [CharP F 2] [Algebra.FiniteType F R] in
theorem transfer_intersection (e : A ≃ₐ[F] B) (K N : Ideal B)
    (h : K.comap e.toAlgHom ⊓ N.comap e.toAlgHom =
      K.comap e.toAlgHom * N.comap e.toAlgHom) :
    K ⊓ N = K * N := by
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  have hm : x ∈ K.comap e.toAlgHom ⊓ N.comap e.toAlgHom := ⟨hy.1,hy.2⟩
  have hx := Ideal.mem_map_of_mem e.toAlgHom (h.le hm)
  rw [Ideal.map_mul,Ideal.map_comap_of_surjective e.toAlgHom e.surjective,
    Ideal.map_comap_of_surjective e.toAlgHom e.surjective] at hx
  exact hx

/-- Specialize even a bad graph intersection to a good direction. -/
theorem graph_limit [IsDomain D] (x : G.Point D) (s : G.Smooth) (I : Ideal R)
    (γ : R →ₐ[F] F[X]) (h₀ : Motion.atPoint γ 0 = G.ε)
    (ht : let K := RingHom.ker (atVector D (tangentPoint G γ))
          K ⊓ inBundle x s I = K * inBundle x s I)
    (h₁ : FirstIntersection ((right x).translated (Motion.atPoint γ 1)) I) :
    Joined F ((inBundle x s I).map (atVector D (tangentPoint G γ)))
      ((right x).pulled I (Motion.atPoint γ 1)) := by
  let J := graphIdeal x.eval
  let L := productIdeal F D I
  let e := normalCoordinates x s
  let N := RingHom.ker (coneMap F J L)
  obtain ⟨v,hv,he⟩ := graph_direction x s h₀
  have hn : inBundle x s I = N.comap e.toAlgHom := by ext; rfl
  have hk : RingHom.ker (atVector D (tangentPoint G γ)) = (RingHom.ker v).comap e.toAlgHom := by
    rw [← he]
    ext
    rfl
  have hh := transfer_intersection e (RingHom.ker v) N (by
    rw [← hk,← hn];exact ht)
  have hm : (inBundle x s I).map (atVector D (tangentPoint G γ)) = N.map v := by
    rw [← he,← Ideal.map_mapₐ,hn,Ideal.map_comap_of_surjective e.toAlgHom e.surjective]
  have hf := movingGraph_eval x γ 1
  rw [map_one] at hf
  rw [hm,Motion.pulled,← graph_image _ I]
  exact cone_limit (fun d => ⟨_,pathGraph_right _ d⟩) hv hh hf h₁

#print axioms graph_limit

end GraphDirection

/-!
## Giving polynomial paths prescribed velocities

Simple connectivity controls the toral part of the velocity even in
characteristic two. A second-order reparametrization independently
corrects the final point.
-/

section Velocities

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC _root_.PhaseTwo.Span _root_.PhaseTwo.DerivedCover
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.Extension.Splitting
open CharTwo.Extension.Integration CharTwo.Highest Polynomial
open scoped TensorProduct
variable {k : Type} [Field k] [Algebra k A] {H : AffineGroup k A}
  [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : H.Flag} {d : T.Data}
set_option maxHeartbeats 700000

/-- In the simply connected case, even simple pairings force 2-divisibility
in the character group. This supplies the toral directions. -/
theorem full_velocities (hs : Semisimple H) (hc : SimplyConnected H) (d : T.Data) :
    nullSpan H = ⊤ := by
  let := hs.reductive.domain
  obtain ⟨rank,nd⟩ := root_structure k H hs.reductive T d
  let p := rank.rootGroups nd
  have hp : p.RootSpaces := rank.spaces nd
  have hr := null_roots p
  refine top_unique fun v _ => hp.lie_cases rank.central LinearMap.id (nullSpan H) ?_
    (fun a ha => (hr a ha).1) (fun a ha => (hr a ha).2) v
  intro u ht
  let χ : T.P →+ k :=
    { toFun := fun a => T.T.dChar a u
      map_zero' := T.T.dChar_zero ht
      map_add' := T.T.dChar_add ht }
  have hh (a) (ha : EvenWeight d a) : χ a = 0 := by
    have he := _root_.PhaseTwo.ManuscriptNormal.coordinates hs hc d
    choose z hz using ha
    obtain ⟨b,hb⟩ := he.surjective z
    have hab : a = b + b := by
      apply he.injective
      rw [map_add,hb]
      exact funext hz
    rw [hab,map_add,CharTwo.add_self_eq_zero]
  obtain ⟨c,hc'⟩ := toral_expansion χ hh
  have he : u = ∑ i, c i • (rootAt p i).corootTangent := by
    apply sub_eq_zero.mp
    apply T.T.dChar_detect
    · exact Submodule.sub_mem _ ht (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (rootAt p i).coroot_mem)
    intro a
    rw [map_sub,map_sum,sub_eq_zero]
    exact (hc' a).trans (Finset.sum_congr rfl fun i _ => by
      rw [map_smul,smul_eq_mul,Root.coroot_pair])
  rw [LinearMap.id_apply,he]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hr.coroot (null_stable H) (node_root i))

#print axioms full_velocities

open CharTwo.AstraSprint.Lines
variable {G : AffineGroup F R}

theorem reparametrize (x : G.Point F[X]) (p : F[X]) (t : F) :
    Point.specializeAt t (Point.extend (aeval p) x) = Point.specializeAt (p.eval t) x := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  rw [Point.specializeAt_eval,Point.specializeAt_eval,Point.extend_eval]
  change ((x.eval a).comp p).eval t = _
  rw [eval_comp]

theorem realize_velocity (hs : Semisimple H) (hc : SimplyConnected H) (d : T.Data)
    (v : H.lie) : ∃ x : H.Point k[X], Point.specializeAt 0 x = 1 ∧ x.pathTerm 1 = v.val := by
  have hv : v ∈ nullSpan H := by rw [full_velocities hs hc d]; exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    let z : Null H := ⟨v,hv⟩
    refine ⟨⟨path hs.reductive z⟩,?_,?_⟩
    · apply Point.ext
      apply AlgHom.ext
      intro a
      rw [Point.specializeAt_eval,← coeff_zero_eq_eval_zero,Point.one_eval,
        Algebra.algebraMap_self_apply]
      exact path_constant hs.reductive z a
    ext a
    rw [Point.pathTerm_apply]
    exact path_linear hs.reductive z a
  | zero => exact ⟨1,map_one _,Point.pathTerm_one⟩
  | add u v _ _ hu hv =>
    obtain ⟨x,hx,hx'⟩ := hu
    obtain ⟨y,hy,hy'⟩ := hv
    exact ⟨x*y,by rw [map_mul,hx,hy,one_mul],by rw [Point.pathTerm_mul hx hy,hx',hy'];rfl⟩
  | smul c v _ hv =>
    obtain ⟨x,hx,hx'⟩ := hv
    refine ⟨Point.extend (aeval (C c * X)) x,?_,?_⟩
    · rw [reparametrize,eval_mul,eval_X,mul_zero,hx]
    change _ = c • v.val
    rw [← hx']
    ext a
    rw [Point.pathTerm_apply,Point.extend_eval]
    change ((x.eval a).comp (C c * X)).coeff 1 = c * (x.pathTerm 1).lin a
    rw [comp_C_mul_X_coeff,pow_one,Point.pathTerm_apply,mul_comm]
    rfl

#print axioms realize_velocity

theorem special_eval (x : G.Point F[X]) (t : F) :
    (Point.specializeAt t x).eval = Motion.atPoint x.eval t := by
  apply AlgHom.ext
  intro a
  rw [Point.specializeAt_eval,Motion.atPoint,AlgHom.comp_apply,coe_aeval_eq_eval]

theorem one_counit : (1 : G.Point F).eval = G.ε := by
  apply AlgHom.ext
  intro a
  rw [Point.one_eval,Algebra.algebraMap_self_apply]

/-- Alter the second endpoint while preserving the derivative at zero. -/
theorem set_endpoint (S : Paths F R) (hs : G.ε ∈ S.points)
    {z : R →ₐ[F] F} (hz : z ∈ S.points) (γ : R →ₐ[F] F[X])
    (hγ : Motion.atPoint γ 0 = G.ε) :
    ∃ δ : R →ₐ[F] F[X], Motion.atPoint δ 0 = G.ε ∧ Motion.atPoint δ 1 = z ∧
      ∀ a, (δ a).coeff 1 = (γ a).coeff 1 := by
  obtain ⟨η,hη₀,hη₁⟩ := S.connect _ hs _ hz
  let x : G.Point F[X] := ⟨γ⟩
  let y : G.Point F[X] := ⟨η⟩
  have hx : Point.specializeAt 0 x = 1 :=
    Point.ext ((special_eval x _).trans (hγ.trans one_counit.symm))
  have hy : Point.specializeAt 0 y = 1 :=
    Point.ext ((special_eval y _).trans (hη₀.trans one_counit.symm))
  let w := Point.extend (aeval (X^2 : F[X])) (x⁻¹ * y)
  have hw₀ : Point.specializeAt 0 w = 1 := by
    dsimp only [w]
    rw [reparametrize,eval_pow,eval_X,zero_pow (by decide),map_mul,
      map_inv,hx,hy,inv_one,one_mul]
  have hw₁ : w.pathTerm 1 = 0 := by
    ext a
    rw [Point.pathTerm_apply]
    change (expand F 2 ((x⁻¹*y).eval a)).coeff 1 = 0
    rw [coeff_expand (by decide),ite_eq_right (by decide)]
  refine ⟨(x*w).eval,?_,?_,fun a => ?_⟩
  · rw [← special_eval,map_mul,hx,hw₀,one_mul,one_counit]
  · dsimp only [w]
    rw [← special_eval,map_mul,reparametrize,eval_pow,eval_X,one_pow,map_mul,map_inv,
      mul_inv_cancel_left,special_eval]
    exact hη₁
  have he : (x*w).pathTerm 1 = x.pathTerm 1 := by
    rw [Point.pathTerm_mul hx hw₀,hw₁,add_zero]
  have he' := congrArg (fun u : G.Dual => u.lin a) he
  rw [Point.pathTerm_apply,Point.pathTerm_apply] at he'
  exact he'

#print axioms set_endpoint

end Velocities

/-!
## Zariski density of directions over the extension field

Use the associated graded to compare tangent coordinates. The bases over
the two fields need not match. Extension of polynomial paths from the
ground field already suffices, including for imperfect extensions.
-/

section TangentDensity

open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover Polynomial
open scoped TensorProduct
variable {G : AffineGroup F R} [CharP F 2] [Algebra.FiniteType F R]

def DenseDirections (G : AffineGroup F R) : Prop :=
  ∀ p : G.Q, p ≠ 0 → ∃ γ : R →ₐ[F] F[X],
    Motion.atPoint γ 0 = G.ε ∧ tangentPoint G γ p ≠ 0

/-- Get a general direction and the desired final point simultaneously. -/
theorem DenseDirections.to_point (hd : DenseDirections G) (S : Paths F R)
    (hs : G.ε ∈ S.points) {z : R →ₐ[F] F} (hz : z ∈ S.points) (p : G.Q) (hp : p ≠ 0) :
    ∃ γ : R →ₐ[F] F[X], Motion.atPoint γ 0 = G.ε ∧ Motion.atPoint γ 1 = z ∧
      tangentPoint G γ p ≠ 0 := by
  obtain ⟨γ,hγ,hp'⟩ := hd p hp
  obtain ⟨δ,hδ,hz',he⟩ := set_endpoint S hs hz γ hγ
  refine ⟨δ,hδ,hz',?_⟩
  simpa only [tangentPoint,he] using hp'

theorem path_character {γ : R →ₐ[F] F[X]} (hγ : Motion.atPoint γ 0 = G.ε) :
    ∃ ρ : G.Adic →ₐ[F] F,
      (∀ n a (ha : a ∈ adic G.m n), ρ (term (adic G.m) n a ha) = (γ a).coeff n) ∧
      ρ.comp G.fromPolynomial = tangentPoint G γ := by
  have hc (a : R) (ha : a ∈ G.m) : (γ a).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero,← coe_aeval_eq_eval]
    exact (DFunLike.congr_fun hγ a).trans ((G.mem_m a).mp ha)
  obtain ⟨ρ,_,he⟩ := path_direction hc
  refine ⟨ρ,he,?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,G.coordLift_term,he,tangentPoint,MvPolynomial.aeval_X]

variable {k : Type} [Field k] [Algebra k A] {H : AffineGroup k A}
  [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : H.Flag}
set_option maxHeartbeats 700000

theorem prescribe_coordinates (hs : Semisimple H) (hc : SimplyConnected H) (d : T.Data)
    (u : H.Index → k) : ∃ x : H.Point k[X], Point.specializeAt 0 x = 1 ∧
      tangentPoint H x.eval = MvPolynomial.aeval u := by
  let v := H.lieBasis.equivFun.symm u
  obtain ⟨x,hx,he⟩ := realize_velocity hs hc d v
  refine ⟨x,hx,?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  rw [tangentPoint,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  have h := x.pathTerm_apply 1 (H.coordLift i)
  rw [he,H.coordLift_apply] at h
  exact h.symm.trans (congrFun (H.lieBasis.equivFun.apply_symm_apply u) i)

variable (E : Type) [Field E] [Algebra k E] [CharP E 2]

omit [IsAlgClosed k] [CharP k 2] [CharP E 2] [Algebra.FiniteType k A] in
theorem scalar_coeff (x : H.Point k[X]) (a : A) (n : ℕ) :
    (scalarPath E x (Scalar.incl k E A a)).coeff n =
      algebraMap k E ((x.eval a).coeff n) := by
  rw [Scalar.incl_apply,scalarPath,Scalar.extend_one,AlgHom.comp_apply]
  change ((x.eval a).map (algebraMap k E)).coeff n = _
  rw [coeff_map]

/-- A polynomial that vanishes on the jets of all scalar-extended paths
is zero. Passing through the associated graded avoids choosing compatible
bases for the two Lie algebras. -/
theorem dense_extended (hs : Semisimple H) (hc : SimplyConnected H) (d : T.Data) :
    let _ : Algebra.FiniteType E (E ⊗[k] A) := Algebra.FiniteType.baseChange E
    DenseDirections (H.extendField E) := by
  intro inst
  let G := H.extendField E
  intro p hp
  by_contra! hv
  let w := G.fromPolynomial p
  have hb := H.scalarAdic_extends E
  have hz (f : E →ₗ[k] k) : hb.part f w = 0 := by
    obtain ⟨r,hr⟩ := H.fromPolynomial_surjective (hb.part f w)
    suffices r = 0 by rw [← hr,this,map_zero]
    apply CharTwo.Highest.mvPolynomial_eq_zero_of_aeval
    intro u
    obtain ⟨x,hx,hu⟩ := prescribe_coordinates hs hc d u
    have ha : Motion.atPoint x.eval 0 = H.ε := by rw [← special_eval,hx,one_counit]
    have ha' : Motion.atPoint (scalarPath E x) 0 = G.ε := by
      simpa only [map_zero,hx,constant_one] using scalarPath_at (F := E) x 0
    obtain ⟨ρ,he,hρ⟩ := path_character ha
    obtain ⟨ρ',he',hρ'⟩ := path_character ha'
    have hcompat (b : H.Adic) : ρ' (H.scalarAdic E b) = algebraMap k E (ρ b) := by
      induction b using gr_induction (adic H.m) with
      | zero => simp only [map_zero]
      | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
      | hom n a ha => rw [H.scalarAdic_term,he',he,scalar_coeff]
    have hw : ρ' w = 0 := by
      change (ρ'.comp G.fromPolynomial) p = _
      rw [hρ']
      exact hv _ ha'
    rw [← hu,← hρ,AlgHom.comp_apply,hr,← hb.part_natural (Scalar.Extends.field k E)
      ρ ρ' hcompat,hw,map_zero]
  apply hp
  apply (G.fromPolynomial_bijective (hs.reductive.extendField E).smooth).injective
  rw [map_zero]
  change w = 0
  obtain ⟨s,he⟩ := hb.expand w
  rw [← he]
  exact Finset.sum_eq_zero (fun i _ => by rw [hz,map_zero,smul_zero])

#print axioms DenseDirections.to_point
#print axioms path_character
#print axioms prescribe_coordinates
#print axioms dense_extended

end TangentDensity

/-!
## The dimension bound for the cone of any closed subscheme

A prime over the equations of the cone contains the cone equations
of some prime containing the given ideal. This argument concerns support
only. The fundamental cycle will retain the entire nonreduced structure.
-/

section SchemeBound

open CharTwo CharTwo.AffineGroup CharTwo.Symbol PhaseTwo.Orbit
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}

variable {J L M N : Ideal A}

variable (F J) in
theorem cone_product (h : L * M ≤ N) :
    RingHom.ker (coneMap F J L) * RingHom.ker (coneMap F J M) ≤
      RingHom.ker (coneMap F J N) := by
  refine Ideal.mul_le.mpr fun u hu v hv => ?_
  refine cone_induction (P := fun t => t*v ∈ RingHom.ker (coneMap F J N)) hu
    (by rw [zero_mul];exact Ideal.zero_mem _) (fun a b ha hb => by
      rw [add_mul];exact Ideal.add_mem _ ha hb) ?_
  intro n a ha hl
  refine cone_induction (P := fun t => term (adic J) n a ha * t ∈
    RingHom.ker (coneMap F J N)) hv (by rw [mul_zero];exact Ideal.zero_mem _)
    (fun a b ha hb => by rw [mul_add];exact Ideal.add_mem _ ha hb) ?_
  intro m b hb hm
  rw [term_mul,RingHom.mem_ker,coneMap,gradedQuot_term,term_eq_zero_iff]
  rw [show Ideal.Quotient.mkₐ F N (a*b) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.mul_mem_mul hl hm))]
  exact Ideal.zero_mem _

variable [CharP F 2] [Algebra.FiniteType F R] {x : G.Point D}

theorem inBundle_product (s : G.Smooth) {I P Q : Ideal R} (h : P * Q ≤ I) :
    inBundle x s P * inBundle x s Q ≤ inBundle x s I := by
  have hp : productIdeal F D P * productIdeal F D Q ≤ productIdeal F D I := by
    rw [productIdeal,productIdeal,productIdeal,← Ideal.map_mul]
    exact Ideal.map_mono h
  refine Ideal.mul_le.mpr fun u hu v hv => ?_
  change normalCoordinates x s (u*v) ∈ RingHom.ker (coneMap F (graphIdeal x.eval) (productIdeal F D I))
  rw [map_mul]
  exact cone_product F _ hp (Ideal.mul_mem_mul hu hv)

theorem prime_below (s : G.Smooth) {I : Ideal R} {K : Ideal (G.Q ⊗[F] D)}
    (hk : K.IsPrime) (h : inBundle x s I ≤ K) :
    ∃ P : Ideal R, P.IsPrime ∧ I ≤ P ∧ inBundle x s P ≤ K := by
  let _ := Algebra.FiniteType.isNoetherianRing F R
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    have htop : I ≠ ⊤ := by
      rintro rfl
      apply hk.ne_top
      apply (Ideal.eq_top_iff_one _).mpr
      apply h
      change normalCoordinates x s 1 ∈ RingHom.ker (coneMap F _ _)
      apply restriction_le
      rw [restriction,productIdeal,Ideal.map_top,Ideal.map_top]
      exact Submodule.mem_top
    by_cases hi : I.IsPrime
    · exact ⟨I,hi,le_rfl,h⟩
    rw [Ideal.isPrime_iff,and_iff_right htop] at hi
    push Not at hi
    obtain ⟨a,b,hab,ha,hb⟩ := hi
    have hp : residual I a * cut I a ≤ I := by
      refine Ideal.mul_le.mpr fun y hy z hz => ?_
      obtain ⟨c,hc⟩ := mem_cut_iff.mp hz
      rw [show y*z = y*(z-a*c) + (a*y)*c by ring]
      exact I.add_mem (I.mul_mem_left _ hc) (I.mul_mem_right _ hy)
    have hn : I < residual I a := lt_of_le_not_ge (fun y hy => I.mul_mem_left a hy)
      (fun le => hb (le hab))
    have hm : I < cut I a := lt_of_le_not_ge le_sup_left
      (fun le => ha ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans le)))
    rcases hk.mul_le.mp ((inBundle_product s hp).trans h) with he|he
    · obtain ⟨P,hP,hl,hg⟩ := ih _ hn he
      exact ⟨P,hP,hn.le.trans hl,hg⟩
    obtain ⟨P,hP,hl,hg⟩ := ih _ hm he
    exact ⟨P,hP,hm.le.trans hl,hg⟩

#print axioms prime_below

attribute [local instance] tensor_finiteType
variable [IsDomain R] [Algebra.FiniteType F D]

theorem cone_bound_scheme (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    {I : Ideal R} (hi : (codimThree F R).bound I) :
    (codimThree F (G.Q ⊗[F] D)).bound (inBundle x s I) := by
  by_cases ht : inBundle x s I = ⊤
  · exact Or.inl ht
  let _ := Ideal.Quotient.nontrivial_iff.mpr ht
  let B := (G.Q ⊗[F] D) ⧸ inBundle x s I
  obtain ⟨T,hT,_,hB⟩ := top_component (A := B) F
  let q : G.Q ⊗[F] D →ₐ[F] B ⧸ T :=
    (Ideal.Quotient.mkₐ F T).comp (Ideal.Quotient.mkₐ F (inBundle x s I))
  have hq : Function.Surjective q :=
    (Ideal.Quotient.mkₐ_surjective F T).comp (Ideal.Quotient.mkₐ_surjective F _)
  have hle : inBundle x s I ≤ RingHom.ker q := by
    intro u hu
    unfold q
    rw [RingHom.mem_ker,AlgHom.comp_apply,
      show Ideal.Quotient.mkₐ F (inBundle x s I) u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu,
      map_zero]
  obtain ⟨P,hP,hIP,hg⟩ := prime_below s (RingHom.ker_isPrime q) hle
  have hl := (bounded F hi hIP).resolve_left hP.ne_top
  have he : trdeg F ((G.Q ⊗[F] D) ⧸ RingHom.ker q) = trdeg F (B ⧸ T) :=
    (Ideal.quotientKerAlgEquivOfSurjective hq).trdeg_eq
  have hm : trdeg F B ≤ trdeg F R :=
    hB.trans (he.ge.trans ((dim_le F hg).trans ((prime_cone_dim hd x s P).trans hl)))
  right
  rw [(hd G.Q).2,tangent_dimension G s]
  exact add_le_add_left hm _

#print axioms cone_bound_scheme

end SchemeBound

/-!
## Scheme multiplicities and existence of the graph pullback

For every closed subscheme of the right dimension or smaller, applying
the graph formula to its fundamental cycle gives the class of its actual
normal cone, followed by inverse bundle projection. No prior pullback or
non-vanishing assumption is needed in the existence theorem.
-/

section SchemeRule

open AffineDivisor CharTwo CharTwo.AffineGroup
open scoped TensorProduct
attribute [local instance] tensor_finiteType
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}
  [Algebra.FiniteType F D] [Algebra.FiniteType F R]
  {x : G.Point D} {S : Paths F R}
set_option maxHeartbeats 700000

/-- Compare zero-cycles with the principal-divisor presentation on D. -/
theorem zero_comparison (hd' : trdeg F D = 3) :
    ∃ e : CH₀ F D ≃ₗ[ℤ] OrdinaryChow F D,
      ∀ I (h : Module.Finite F (D ⧸ I)) (hi : (codimThree F D).bound I),
        e (pointClass F I h) = schemeClass F I hi := by
  obtain ⟨g,hg⟩ := ordinary_comparison F D
  let e := changeBound (F := F) (codim_zero hd')
  refine ⟨e.symm.trans g,fun I h hi => ?_⟩
  have he : e (cl F _ I hi) = pointClass F I h := change_class (codim_zero hd') I hi h
  rw [LinearEquiv.trans_apply,← he,LinearEquiv.symm_apply_apply,hg]

variable [IsDomain R]

variable [CharP F 2]
  {e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D)}
  {ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D}

/-- A formula in terms of cones and ordinary cycle classes only. -/
def ConeRule (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    (e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D))
    (ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D) : Prop :=
  ∀ I h, ψ (schemeClass F I h) =
    e.symm (schemeClass F (inBundle x s I) (cone_bound_scheme hd x s h))

theorem ConeRule.prime {hd : IntegralThree F D} {s : G.Smooth}
    (h : ConeRule hd x s e ψ) (P : Component F R) :
    ψ (primeClass P) = coneClass hd x s e P := by
  rw [← scheme_prime]
  exact h _ _

theorem ConeRule.unique {hd : IntegralThree F D} {s : G.Smooth}
    {χ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D}
    (h : ConeRule hd x s e ψ) (g : ConeRule hd x s e χ) : ψ = χ :=
  ext_primes fun P => (h.prime P).trans (g.prime P).symm

theorem ConeRule.full {hd : IntegralThree F D} {s : G.Smooth}
    (h : ConeRule hd x s e ψ) (he : IsProjection e)
    {I : Ideal R} (hi : (codimThree F R).bound I) (hc : GraphCone x.eval I)
    (hb : (codimThree F D).bound (I.map x.eval)) :
    ψ (schemeClass F I hi) = schemeClass F (I.map x.eval) hb := by
  obtain ⟨g,hg⟩ := he _ hb
  apply e.injective
  rw [h I hi,LinearEquiv.apply_symm_apply,hg]
  exact scheme_congr ((cone_is_bundle x s I).mp hc) _ _

#print axioms zero_comparison
#print axioms ConeRule.full

variable [Infinite F] [IsDomain D]

theorem cone_for_value (hd : IntegralThree F D) (hd' : trdeg F D = 3)
    (s : G.Smooth) (hdense : DenseDirections G) (he : IsProjection e)
    (hs : G.ε ∈ S.points) {I : Ideal R} (hi : (codimThree F R).bound I)
    {v : OrdinaryChow F D} (h : Usually S fun z => ∃ hb,
      v = schemeClass F ((right x).pulled I z) hb) :
    v = e.symm (schemeClass F (inBundle x s I) (cone_bound_scheme hd x s hi)) := by
  let _ := (hd G.Q).1
  obtain ⟨e',he',hsec⟩ := bundle_iso (ι := G.Index) (hd G.Q).2 hd'
  have eq := projection_unique he he'
  subst e'
  obtain ⟨z,hz,⟨hb,hval⟩,hc⟩ :=
    (h.both (Usually.open_set (generic_graph_cone (right x) I))).get
  let K := inBundle x s I
  obtain ⟨p,hp,ht⟩ := Usually.both (hsec K (cone_bound_scheme hd x s hi)) (vector_transverse K)
  obtain ⟨γ,h₀,h₁,hγ⟩ := hdense.to_point S hs hz p hp
  obtain ⟨⟨ha,ha'⟩,hv⟩ := ht (tangentPoint G γ) (Set.mem_univ _) hγ
  have hj := graph_limit x s I γ h₀ hv (by rw [h₁]; exact hc.first)
  rw [h₁] at hj
  exact hval.trans ((scheme_joined hj ha hb).symm.trans ha'.symm)

/-- The release value test on each closed subscheme is equivalent to the
cone formula, including its multiplicities. -/
theorem value_iff_cone (hd : IntegralThree F D) (hd' : trdeg F D = 3)
    (s : G.Smooth) (hdense : DenseDirections G) (he : IsProjection e)
    (hs : G.ε ∈ S.points) (g : CH₀ F D ≃ₗ[ℤ] OrdinaryChow F D)
    (hg : ∀ I (h : Module.Finite F (D ⧸ I)) (hi : (codimThree F D).bound I),
      g (pointClass F I h) = schemeClass F I hi)
    {I : Ideal R} (hi : (codimThree F R).bound I) (y : CH₀ F D) :
    (right x).Value S I y ↔
      g y = e.symm (schemeClass F (inBundle x s I) (cone_bound_scheme hd x s hi)) := by
  have forward (v : CH₀ F D) (h : (right x).Value S I v) :
      g v = e.symm (schemeClass F (inBundle x s I) (cone_bound_scheme hd x s hi)) := by
    apply cone_for_value hd hd' s hdense he hs hi
    obtain ⟨p,hp,hz⟩ := h
    refine ⟨p,hp,fun z hsz hzp => ?_⟩
    obtain ⟨hf,hf'⟩ := hz z hsz hzp
    have hb : (codimThree F D).bound ((right x).pulled I z) := by
      rw [codim_zero hd']
      exact hf
    exact ⟨hb,(congrArg g hf'.symm).trans (hg _ hf hb)⟩
  refine ⟨forward y,fun hy => ?_⟩
  obtain ⟨v,hv⟩ := (right x).value_exists S hd.upper I hi
  rwa [g.injective (hy.trans (forward v hv).symm)]

/-- Equality for the release's closed-subscheme presentation, for any
choice of the two class-preserving isomorphisms supplied above. -/
theorem pullback_iff_cone_rule (hd : IntegralThree F D) (hd' : trdeg F D = 3)
    (s : G.Smooth) (hdense : DenseDirections G) (he : IsProjection e)
    (hs : G.ε ∈ S.points)
    (r : CH3 F R ≃ₗ[ℤ] OrdinaryChow F R) (g : CH₀ F D ≃ₗ[ℤ] OrdinaryChow F D)
    (hr : ∀ I h, r (cl F _ I h) = schemeClass F I h)
    (hg : ∀ I (h : Module.Finite F (D ⧸ I)) (hi : (codimThree F D).bound I),
      g (pointClass F I h) = schemeClass F I hi)
    (φ : CH3 F R →ₗ[ℤ] CH₀ F D) :
    (right x).Pullback S φ ↔
      ConeRule hd x s e (g.toLinearMap.comp (φ.comp r.symm.toLinearMap)) := by
  unfold Motion.Pullback ConeRule
  refine forall_congr' fun I => forall_congr' fun hi => ?_
  rw [value_iff_cone hd hd' s hdense he hs g hg hi,← hr I hi]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

/-- For every morphism into the group, the closed-scheme formula determines
a unique homomorphism. The projection exists independently by bundle_iso. -/
theorem cone_rule_exists (hd : IntegralThree F D)
    (hd' : trdeg F D = 3) (x : G.Point D) (s : G.Smooth)
    (hdense : DenseDirections G) (he : IsProjection e) (hs : G.ε ∈ S.points) :
    ∃! ψ, ConeRule hd x s e ψ := by
  obtain ⟨φ,hφ⟩ := (right x).pullback S hd.upper
  obtain ⟨r,hr⟩ := ordinary_comparison F R
  obtain ⟨g,hg⟩ := zero_comparison hd'
  have h := (pullback_iff_cone_rule hd hd' s hdense he hs r g hr hg φ).mp hφ
  exact ⟨_,h,fun _ k => k.unique h⟩

omit [Infinite F] [IsDomain D] in
theorem ConeRule.graph {hd : IntegralThree F D} {s : G.Smooth}
    (h : ConeRule hd x s e ψ) (he : IsProjection e) : GraphRule x.eval ψ := by
  intro P hP hb
  rw [← scheme_prime]
  exact h.full he _ ((fullCone_iff_bijective (F := F) _ _).mpr hP) hb

/-- The original translating criterion and the independent graph formula
for all closed subschemes are equivalent, including excess intersections. -/
theorem onPrimes_iff_cone_rule (hd : IntegralThree F D)
    (hd' : trdeg F D = 3) (x : G.Point D) (s : G.Smooth) (hdense : DenseDirections G)
    (he : IsProjection e) (hs : G.ε ∈ S.points)
    (φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D) :
    OnPrimes (right x) S φ ↔ ConeRule hd x s e (transport φ) := by
  rw [onPrimes_iff_graph_rule hs hd.upper hd']
  refine ⟨fun h => ?_,fun h => h.graph he⟩
  obtain ⟨ψ,hψ,_⟩ := cone_rule_exists hd hd' x s hdense he hs
  rw [(enough_of_dimension x S hs hd.upper hd').unique h (hψ.graph he)]
  exact hψ

/-- Both release prescriptions give this particular map for this particular
morphism. The choice of a dense set containing the identity is immaterial. -/
def SamePullback (x : G.Point D) (ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D) : Prop :=
  (∃ S : Paths F R, G.ε ∈ S.points) ∧
  ∃ (r : CH3 F R ≃ₗ[ℤ] OrdinaryChow F R) (g : CH₀ F D ≃ₗ[ℤ] OrdinaryChow F D),
    (∀ I h, r (cl F _ I h) = schemeClass F I h) ∧
    (∀ I (h : Module.Finite F (D ⧸ I)) (hi : (codimThree F D).bound I),
      g (pointClass F I h) = schemeClass F I hi) ∧
    ∀ S : Paths F R, G.ε ∈ S.points →
      (∀ φ, OnPrimes (right x) S φ ↔ transport φ = ψ) ∧
      (∀ χ, (right x).Pullback S χ ↔ g.toLinearMap.comp (χ.comp r.symm.toLinearMap) = ψ)

theorem ConeRule.same_pullback {hd : IntegralThree F D} (hd' : trdeg F D = 3)
    {s : G.Smooth} (hdense : DenseDirections G) (he : IsProjection e)
    (hs : G.ε ∈ S.points) (h : ConeRule hd x s e ψ) : SamePullback x ψ := by
  obtain ⟨r,hr⟩ := ordinary_comparison F R
  obtain ⟨g,hg⟩ := zero_comparison hd'
  have hu (u) : ConeRule hd x s e u ↔ u = ψ :=
    ⟨fun k => k.unique h,fun k => k.symm ▸ h⟩
  refine ⟨⟨S,hs⟩,r,g,hr,hg,fun T ht => ⟨fun φ => ?_,fun χ => ?_⟩⟩
  · exact (onPrimes_iff_cone_rule hd hd' x s hdense he ht φ).trans (hu _)
  exact (pullback_iff_cone_rule hd hd' s hdense he ht r g hr hg χ).trans (hu _)

#print axioms value_iff_cone
#print axioms pullback_iff_cone_rule
#print axioms ConeRule.same_pullback
#print axioms cone_for_value
#print axioms cone_rule_exists
#print axioms onPrimes_iff_cone_rule

end SchemeRule

/-!
## Equality with the graph and normal-cone pullback on every prime

The formula uses the actual normal cone of the possibly improper intersection,
embedded in the normal bundle of the graph. Its fundamental class is taken
to the base by inverse flat pullback.
-/

section Gysin

open AffineDivisor CharTwo CharTwo.AffineGroup
open scoped TensorProduct
attribute [local instance] tensor_finiteType
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}
  [CharP F 2] [Algebra.FiniteType F R] [IsDomain R] [Algebra.FiniteType F D]
  {x : G.Point D} {S : Paths F R} {φ : PrimeChow F R →ₗ[ℤ] PrimeChow F D}
  {e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D)}
set_option maxHeartbeats 750000

def coneCycleMap (hd : IntegralThree F D) (x : G.Point D) (s : G.Smooth)
    (e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D)) :
    IntegralCycles F R →ₗ[ℤ] OrdinaryChow F D :=
  Finsupp.linearCombination ℤ (coneClass hd x s e)

theorem cone_single (hd : IntegralThree F D) (s : G.Smooth) (P : Component F R) :
    coneCycleMap hd x s e (Finsupp.single P 1) = coneClass hd x s e P := by
  exact (Finsupp.linearCombination_single ℤ (v := coneClass hd x s e) 1 P).trans (one_smul ℤ _)

variable {ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D}

/-- The independent formula on cycles is the composite with the quotient. -/
theorem ConeRule.on_cycles {hd : IntegralThree F D} {s : G.Smooth}
    (h : ConeRule hd x s e ψ) :
    coneCycleMap hd x s e = ψ.comp (principal F R).mkQ := by
  apply Finsupp.lhom_ext
  intro P n
  rw [show Finsupp.single P n = n • Finsupp.single P (1 : ℤ) from by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,cone_single]
  exact congrArg (n • ·) (h.prime P).symm

theorem ConeRule.descends {hd : IntegralThree F D} {s : G.Smooth}
    (h : ConeRule hd x s e ψ) :
    ∃ hh : principal F R ≤ LinearMap.ker (coneCycleMap hd x s e),
      (principal F R).liftQ (coneCycleMap hd x s e) hh = ψ := by
  have hk : principal F R ≤ LinearMap.ker (coneCycleMap hd x s e) := by
    intro c hc
    rw [LinearMap.mem_ker,h.on_cycles,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hc,map_zero]
  refine ⟨hk,?_⟩
  apply ext_primes
  intro P
  change coneCycleMap hd x s e (Finsupp.single P 1) = _
  rw [cone_single,h.prime]

variable [Infinite F] [IsDomain D]

/-- Equality on all integral cycles before quotienting the source. -/
theorem cone_comparison (hd : IntegralThree F D) (hd' : trdeg F D = 3)
    (s : G.Smooth) (hdense : DenseDirections G) (he : IsProjection e)
    (hs : G.ε ∈ S.points) (h : OnPrimes (right x) S φ) :
    coneCycleMap hd x s e = (transport φ).comp (principal F R).mkQ :=
  ((onPrimes_iff_cone_rule hd hd' x s hdense he hs φ).mp h).on_cycles

/-- The graph construction annihilates every ordinary principal divisor
and its induced pullback equals the transported moving map. -/
theorem cone_descends (hd : IntegralThree F D) (hd' : trdeg F D = 3)
    (s : G.Smooth) (hdense : DenseDirections G) (he : IsProjection e)
    (hs : G.ε ∈ S.points) (h : OnPrimes (right x) S φ) :
    ∃ hh : principal F R ≤ LinearMap.ker (coneCycleMap hd x s e),
      (principal F R).liftQ (coneCycleMap hd x s e) hh = transport φ :=
  ((onPrimes_iff_cone_rule hd hd' x s hdense he hs φ).mp h).descends

#print axioms ConeRule.on_cycles
#print axioms ConeRule.descends
#print axioms cone_comparison
#print axioms cone_descends

end Gysin

/-!
## Checking the full normal cone by a regular sequence on the graph

The calculation is local along the intersection. We can remove components
of the test cycle away from that intersection by clearing denominators.
-/

section RegularGraph

open CharTwo CharTwo.AffineGroup CharTwo.Symbol Algebra.TensorProduct
open scoped TensorProduct
variable {J L M : Ideal A} {D : Type} [CommRing D] [Algebra F D]

/-- Lift regularity of the degree-zero initial form one power at a time. -/
theorem PowerIntersection.adjoin (h : PowerIntersection J L) {a : A}
    (hr : RegularOn (grBase (adic J) a) (restriction J L)) :
    PowerIntersection J (cut L a) := by
  intro n
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top,top_inf_eq,Ideal.top_mul]
  | succ n ih =>
    refine le_antisymm ?_ Ideal.mul_le_inf
    intro w hw
    have h₁ : w ∈ J^n * cut L a := by
      rw [← ih]
      exact ⟨Ideal.pow_le_pow_right (Nat.le_succ n) hw.1,hw.2⟩
    rw [cut,Ideal.mul_sup] at h₁
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h₁
    obtain ⟨b,hb,rfl⟩ := Ideal.mem_mul_span_singleton.mp hv
    obtain ⟨hu',ht⟩ := term_of_product hu
    have hb' : term (adic J) n b hb ∈ restriction J L := by
      apply hr
      rw [mul_comm]
      change term (adic J) n b hb * term (adic J) 0 a (mem_zero _ a) ∈ _
      rw [term_mul]
      have hz : term (adic J) n u hu' + term (adic J) n (b*a)
          ((J^n).mul_mem_right a hb) = 0 := by
        rw [term_add,term_eq_zero_iff]
        change u+b*a ∈ J^(n+1)
        rw [he]
        exact hw.1
      exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)).symm ▸
        (restriction J L).neg_mem ht
    obtain ⟨c,hc,hc',hc''⟩ := restriction_proj n hb'
    rw [proj_term,ite_eq_left rfl,term_eq_iff] at hc''
    have hd : b-c ∈ J^(n+1) := hc''
    have hf : w - (b-c)*a ∈ J^(n+1)*L := by
      rw [← h (n+1)]
      refine ⟨(J^(n+1)).sub_mem hw.1 ((J^(n+1)).mul_mem_right _ hd),?_⟩
      rw [← he,sub_mul,add_comm u,add_sub_sub_cancel]
      exact L.add_mem (Ideal.mul_le_right hu) (L.mul_mem_right a (Ideal.mul_le_right hc))
    rw [cut,Ideal.mul_sup]
    exact Submodule.mem_sup.mpr ⟨_,hf,_,Ideal.mem_mul_span_singleton.mpr
      ⟨b-c,hd,rfl⟩,sub_add_cancel _ _⟩

/-- Enlarge the closed ideal only away from the intersection. -/
theorem PowerIntersection.enlarge (h : PowerIntersection J L) (hle : L ≤ M)
    (hc : ∀ w ∈ M, ∃ s : A, s-1 ∈ J ⊔ M ∧ s*w ∈ L) : PowerIntersection J M := by
  intro n
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top,top_inf_eq,Ideal.top_mul]
  | succ n ih =>
    refine le_antisymm ?_ Ideal.mul_le_inf
    intro w hw
    obtain ⟨s,hs,hl⟩ := hc w hw.2
    have ho : w ∈ J^n*M := ih.le ⟨Ideal.pow_le_pow_right (Nat.le_succ n) hw.1,hw.2⟩
    have hsw : s*w ∈ J^(n+1)*M :=
      (Ideal.mul_mono_right hle) ((h (n+1)).le ⟨Ideal.mul_mem_left _ _ hw.1,hl⟩)
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hs
    have hm : (s-1)*w ∈ J^(n+1)*M := by
      rw [← he,add_mul]
      apply Ideal.add_mem
      · rw [pow_succ',mul_assoc]
        exact Ideal.mul_mem_mul hu ho
      rw [mul_comm v w]
      exact Ideal.mul_mem_mul hw.1 hv
    have hh := Ideal.sub_mem _ hsw hm
    rwa [sub_mul,one_mul,sub_sub_cancel] at hh

#print axioms PowerIntersection.adjoin
#print axioms PowerIntersection.enlarge

theorem bundle_regular {G : AffineGroup F R} [CharP F 2] [Algebra.FiniteType F R]
    (x : G.Point D) (s : G.Smooth) {I : Ideal D} {a : D} (h : RegularOn a I) :
    RegularOn (bundleProj x.eval a) (I.map (bundleProj x.eval)) := by
  let e := normalCoordinates x s
  let j := (includeRight : D →ₐ[F] G.Q ⊗[F] D)
  have he : e.toAlgHom.comp j = bundleProj x.eval := normal_over x s
  have hr : residual I a ≤ I := fun y hy => h y hy
  change residual (I.map (bundleProj x.eval)) (bundleProj x.eval a) ≤ _
  rw [← he,← Ideal.map_mapₐ,show e.toAlgHom.comp j a = e (j a) from rfl,
    ← image_residual_equiv]
  apply Ideal.map_mono
  change residual (cylinder F G.Q I) (includeRight a) ≤ _
  rw [cylinder_residual]
  exact Ideal.map_mono hr

theorem graph_empty_equations (f : R →ₐ[F] D) : GraphCone f ⊥ := by
  apply PowerIntersection.fullCone
  intro n
  rw [productIdeal,Ideal.map_bot,inf_bot_eq,Ideal.mul_bot]

variable [Algebra.FiniteType F R] [Algebra.FiniteType F D] {I N : Ideal R}

theorem GraphCone.adjoin {G : AffineGroup F R} [CharP F 2]
    {x : G.Point D} (h : GraphCone x.eval I) (s : G.Smooth) {a : R}
    (hr : RegularOn (x.eval a) (I.map x.eval)) : GraphCone x.eval (cut I a) := by
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  let _ := Algebra.FiniteType.isNoetherianRing F (R ⊗[F] D)
  apply PowerIntersection.fullCone
  rw [productIdeal,← cut_map]
  apply (FullCone.powers h).adjoin
  have he : grBase (adic (graphIdeal x.eval)) ((includeLeft : R →ₐ[F] R ⊗[F] D) a) =
      bundleProj x.eval (x.eval a) := by
    change grZero F (graphIdeal x.eval) ((includeLeft : R →ₐ[F] R ⊗[F] D) a) = _
    rw [← gr_graph,AlgHom.comp_apply,
      show graphMap x.eval ((includeLeft : R →ₐ[F] R ⊗[F] D) a) = x.eval a from DFunLike.congr_fun (graph_left x.eval) a]
  rw [restriction_graph,he]
  exact bundle_regular x s hr

/-- Locally identical equations give identical full-cone tests at a rational point. -/
theorem GraphCone.of_local {f : R →ₐ[F] D} {o : D →ₐ[F] F}
    (h : GraphCone f I) (hle : I ≤ N) (he : N.map f = RingHom.ker o)
    (hc : ∀ u ∈ N, ∃ t : R, o (f t) ≠ 0 ∧ t*u ∈ I) : GraphCone f N := by
  let _ := tensor_finiteType (F := F) (A := R) (B := D)
  let _ := Algebra.FiniteType.isNoetherianRing F (R ⊗[F] D)
  let j := (includeLeft : R →ₐ[F] R ⊗[F] D)
  let p := o.comp f
  apply PowerIntersection.fullCone
  apply (FullCone.powers h).enlarge (Ideal.map_mono hle)
  intro w hw
  have hclear : ∃ t : R, p t ≠ 0 ∧ j t*w ∈ productIdeal F D I := by
    change w ∈ Submodule.span (R ⊗[F] D) (j '' (N : Set R)) at hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      obtain ⟨t,ht,hv⟩ := hc a ha
      exact ⟨t,ht,by rw [← map_mul];exact Ideal.mem_map_of_mem j hv⟩
    | zero => exact ⟨1,by simp,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨t,ht,hx⟩ := hx
      obtain ⟨s,hs,hy⟩ := hy
      refine ⟨t*s,by rw [map_mul];exact mul_ne_zero ht hs,?_⟩
      rw [map_mul,mul_add,mul_right_comm _ _ x,mul_assoc _ _ y]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy)
    | smul a b _ hb =>
      obtain ⟨t,ht,hb⟩ := hb
      exact ⟨t,ht,by rw [smul_eq_mul,mul_left_comm];exact Ideal.mul_mem_left _ _ hb⟩
  obtain ⟨t,ht,hw'⟩ := hclear
  let u := algebraMap F R (p t)⁻¹ * t
  have hu : p u = 1 := by
    dsimp only [u]
    rw [map_mul,p.commutes,Algebra.algebraMap_self_apply,inv_mul_cancel₀ ht]
  refine ⟨j u,?_,by dsimp only [u];rw [map_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hw'⟩
  have hz : graphMap f (j u - 1) ∈ (productIdeal F D N).map (graphMap f) := by
    rw [graph_image,he,RingHom.mem_ker,map_sub,map_one,
      show graphMap f (j u) = f u from DFunLike.congr_fun (graph_left f) u,map_sub,map_one]
    exact sub_eq_zero.mpr hu
  obtain ⟨b,hb,hv⟩ := (Ideal.mem_map_iff_of_surjective _ (graph_surjective f)).mp hz
  refine Submodule.mem_sup.mpr ⟨j u - 1 - b,?_,b,hb,sub_add_cancel _ _⟩
  rw [graphIdeal,RingHom.mem_ker,map_sub,hv,sub_self]

#print axioms GraphCone.adjoin
#print axioms GraphCone.of_local

end RegularGraph

/-!
## Regularity of the three coordinates transverse to the origin

The threefold has four coordinates with one equation. The indices 1, 2, 3
give a regular sequence. The other branch cut by those three equations
will be removed by the equation in index 0.
-/

section Quadric

open CharTwo.ExtensionA204.ChowObstruction _root_.PhaseTwo.Parity MvPolynomial
open scoped TensorProduct

/-- Permute two successive equations for purposes of cancellation. -/
theorem regular_swap {I : Ideal A} {a b : A}
    (ha : RegularOn a I) (hb : RegularOn b (cut I a)) : RegularOn a (cut I b) := by
  intro x hx
  obtain ⟨y,hy⟩ := mem_cut_iff.mp hx
  have h : b*y ∈ cut I a := mem_cut_iff.mpr ⟨x,by simpa only [neg_sub] using I.neg_mem hy⟩
  obtain ⟨z,hz⟩ := mem_cut_iff.mp (hb y h)
  refine mem_cut_iff.mpr ⟨z,ha _ ?_⟩
  rw [show a*(x-b*z) = (a*x-b*y) + b*(y-a*z) by ring]
  exact I.add_mem hy (I.mul_mem_left _ hz)

variable (F) in
def coordinateIdeal (S : Set (Fin 4)) : Ideal (MvPolynomial (Fin 4) F) :=
  Ideal.span (X '' S)

variable (F) in
theorem coordinate_prime (S : Set (Fin 4)) : (coordinateIdeal F S).IsPrime := by
  let v : Fin 4 → MvPolynomial (Fin 4) F := fun i => if i ∈ S then 0 else X i
  let f := aeval (R := F) v
  let q := Ideal.Quotient.mkₐ F (coordinateIdeal F S)
  have h : q.comp f = q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,show f = aeval v from rfl,aeval_X]
    by_cases hi : i ∈ S
    · rw [show v i = 0 from ite_eq_left hi,map_zero]
      have hm : X i ∈ coordinateIdeal F S := Ideal.subset_span ⟨i,hi,rfl⟩
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hm).symm
    rw [show v i = X i from ite_eq_right hi]
  have he : coordinateIdeal F S = RingHom.ker f := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change f (X i) = 0; rw [show f = aeval v from rfl,aeval_X]
      exact ite_eq_left hi
    intro u hu
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q u = 0
    exact (DFunLike.congr_fun h u).symm.trans ((congrArg q (RingHom.mem_ker.mp hu)).trans (map_zero q))
  rw [he]
  exact RingHom.ker_isPrime _

variable (F) in
theorem coordinate_insert (S : Set (Fin 4)) (i : Fin 4) :
    coordinateIdeal F (insert i S) = cut (coordinateIdeal F S) (X i) := by
  rw [coordinateIdeal,Set.image_insert_eq,Ideal.span_insert,cut,coordinateIdeal,sup_comm]

theorem quad_not_in_coordinates (a b : F) {S : Set (Fin 4)} (h : 0 ∉ S) :
    chowPoly a b 1 0 0 0 ∉ coordinateIdeal F S := by
  let v : Fin 4 → F[X] := fun i => if i = 0 then Polynomial.X else 0
  let f := aeval (R := F) v
  have he : coordinateIdeal F S ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change f (X i) = 0; rw [show f = aeval v from rfl,aeval_X]
    exact ite_eq_right (fun e : i = 0 => h (e ▸ hi))
  intro hp
  have hz : f (chowPoly a b 1 0 0 0) = 0 := he hp
  rw [threefold_polynomial,threefold_map,show f ∘ X = v from funext (aeval_X _)] at hz
  have hp' : (Polynomial.X : F[X]) ^ 2 + Polynomial.X = 0 := by
    simpa [threefold,v] using hz
  have h₁ := congrArg (fun p : F[X] => p.coeff 1) hp'
  simp [Polynomial.coeff_X_pow] at h₁

variable (F) in
theorem variable_not_in_coordinates {S : Set (Fin 4)} {i : Fin 4} (h : i ∉ S) :
    X i ∉ coordinateIdeal F S := by
  let f := aeval (R := F) (fun j => if j = i then (1 : F) else 0)
  have he : coordinateIdeal F S ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change f (X j) = 0; rw [show f = aeval _ from rfl,aeval_X]
    exact ite_eq_right (fun e : j = i => h (e ▸ hj))
  intro hp
  have hz : f (X i) = 0 := he hp
  simp [f] at hz

/-- Regularity in the actual coordinate ring over the imperfect field. -/
theorem universal_regular (a b : F) {i : Fin 4} {S : Set (Fin 4)}
    (hi : i ∉ S) (hz : 0 ∉ insert i S) :
    RegularOn (universal a b i) (Ideal.span (universal a b '' S)) := by
  let p := chowPoly a b 1 0 0 0
  let q := Ideal.Quotient.mkₐ F (Ideal.span {p})
  have hx : RegularOn (X i) (coordinateIdeal F S) :=
    fun _ h => ((coordinate_prime F S).mem_or_mem h).resolve_left (variable_not_in_coordinates F hi)
  have hp : RegularOn p (cut (coordinateIdeal F S) (X i)) := by
    rw [← coordinate_insert]
    exact fun _ h => ((coordinate_prime F _).mem_or_mem h).resolve_left
      (quad_not_in_coordinates a b hz)
  have he : Ideal.span (universal a b '' S) = (coordinateIdeal F S).map q := by
    rw [coordinateIdeal,Ideal.map_span,Set.image_image]
    rfl
  have hk : RingHom.ker q = Ideal.span {p} := by
    ext
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [he]
  intro y
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective F (Ideal.span {p}) y
  change q (X i) * q r ∈ _ → q r ∈ _
  rw [← map_mul,mem_image (Ideal.Quotient.mkₐ_surjective F _),
    mem_image (Ideal.Quotient.mkₐ_surjective F _),hk]
  exact regular_swap hx hp r

#print axioms universal_regular

end Quadric

/-!
## The actual intersection in Lemma 10.4

The equations cutting the linear space on the quadric define an ideal
on the group. Take its local part at the image of the origin, exactly
as in the release test. Compute the cone without moving the equations.
-/

section TestIntersection

open CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity
open scoped TensorProduct

variable {a b : F} {U V : Fin 4 → R} {G : AffineGroup F R}

def testIdeal (x : G.Point (Three a b)) (U : Fin 4 → R) : Ideal R :=
  localPart ((origin a b).comp x.eval) (Ideal.span (Set.range U))

/-- The coefficient of U₀ clears the excess fourth generator. -/
theorem clear_fourth (hq : quad a b U V = 0) :
    Ideal.span (Set.range U) ≤ residual (Ideal.span (U '' {1,2,3})) (U 0 + V 0) := by
  let I := Ideal.span (U '' {1,2,3})
  have hm {i : Fin 4} (hi : i ∈ ({1,2,3} : Set (Fin 4))) : U i ∈ I :=
    Ideal.subset_span ⟨i,hi,rfl⟩
  have hc (u : F) {i : Fin 4} (hi : i ∈ ({1,2,3} : Set (Fin 4))) :
      algebraMap F R u * (U i * (U i + V i)) ∈ I :=
    I.mul_mem_left _ (I.mul_mem_right _ (hm hi))
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change (U 0 + V 0) * U i ∈ I
  by_cases hi : i = 0
  · subst i
    have he := I.add_mem (I.add_mem (hc a (i := 1) (by simp)) (hc b (i := 2) (by simp)))
      (hc (a*b) (i := 3) (by simp))
    unfold quad at hq
    rw [add_assoc,add_assoc] at hq
    rw [mul_comm,eq_neg_of_add_eq_zero_left hq,← add_assoc]
    exact I.neg_mem he
  exact I.mul_mem_left _ (hm (by fin_cases i <;> simp_all))

variable [CharP F 2] [Algebra.FiniteType F R] {x : G.Point (Three a b)}

theorem test_coordinates (s : G.Smooth) (hu : ∀ i, x.eval (U i) = universal a b i) :
    GraphCone x.eval (Ideal.span (U '' {1,2,3})) := by
  have step (i : Fin 4) (S : Set (Fin 4)) (hi : i ∉ S) (hz : 0 ∉ insert i S)
      (h : GraphCone x.eval (Ideal.span (U '' S))) :
      GraphCone x.eval (Ideal.span (U '' insert i S)) := by
    rw [Set.image_insert_eq,Ideal.span_insert,sup_comm]
    apply h.adjoin s
    rw [hu,Ideal.map_span,Set.image_image,show (fun j => x.eval (U j)) = universal a b from funext hu]
    exact universal_regular _ _ hi hz
  have h : GraphCone x.eval (Ideal.span (U '' ∅)) := by
    rw [Set.image_empty,Ideal.span_empty]
    exact graph_empty_equations _
  have h3 : GraphCone x.eval (Ideal.span (U '' {3})) := by
    simpa using step 3 ∅ (by decide) (by decide) h
  exact step 1 {2,3} (by decide) (by decide)
    (step 2 {3} (by decide) (by decide) h3)

/-- This includes the full scheme intersection and its normal cone. -/
theorem test_geometry [IsDomain R] (s : G.Smooth) (hn : Normalization F R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : quad a b U V = 0)
    (hu : ∀ i, x.eval (U i) = universal a b i) (hv : x.eval (V 0) = 1) :
    (codimThree F R).bound (testIdeal x U) ∧
    (testIdeal x U).map x.eval = originIdeal a b ∧ GraphCone x.eval (testIdeal x U) ∧
    inBundle x s (testIdeal x U) = cylinder F G.Q (originIdeal a b) := by
  let I := Ideal.span (Set.range U)
  have he : (right x).pulled I G.ε = RingHom.ker (origin a b) := by
    unfold Motion.pulled I
    rw [right_id,Ideal.map_span,← Set.range_comp,
      show x.eval ∘ U = universal a b from funext hu,← origin_span]
  have hd := (right x).cycle_bound hn (fun A _ _ _ => product_dim A ha hb) I he
  rw [right_id] at hd
  have hm := Motion.local_image I he
  rw [Motion.pulled,right_id] at hm
  have hcone : GraphCone x.eval (testIdeal x U) := by
    refine (test_coordinates s hu).of_local ?_ hm ?_
    · exact (Ideal.span_mono (Set.image_subset_range _ _)).trans (le_localPart ((origin a b).comp x.eval) I)
    intro w hw
    obtain ⟨c,hc,he⟩ := hw
    refine ⟨(U 0 + V 0)*c,?_,?_⟩
    · rw [map_mul,map_add,hu,hv,map_mul,map_add,origin_apply,map_one,zero_add,one_mul]
      exact hc
    rw [mul_assoc]
    exact clear_fourth hq he
  refine ⟨hd,hm,hcone,?_⟩
  rw [(cone_is_bundle x s _).mp hcone]
  exact congrArg (cylinder F G.Q) hm

#print axioms test_coordinates
#print axioms test_geometry

end TestIntersection

/-!
## A test of the comparison under polynomial homotopies

The same translated prime works at both ends. The path itself may have
improper intersections at intermediate parameters. Only the endpoint
conditions are used. The conclusion concerns maps to this group.
-/

section Homotopy

open AffineDivisor CharTwo CharTwo.AffineGroup _root_.PhaseTwo.Parity
open scoped TensorProduct
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}
  [Algebra.FiniteType F D] [Algebra.FiniteType F R]
  {x y : G.Point D} {S : Paths F R}
  {φ ψ : OrdinaryChow F R →ₗ[ℤ] OrdinaryChow F D}

omit [Algebra.FiniteType F R] in
/-- For a constant map the only proper inverse images are empty. -/
theorem constant_rule (hd' : trdeg F D = 3) (c : R →ₐ[F] F) :
    GraphRule ((Algebra.ofId F D).comp c) 0 := by
  intro P _ h
  have ht : P.val.map ((Algebra.ofId F D).comp c) = ⊤ := by
    rw [← Ideal.map_mapₐ]
    rcases (P.val.map c).eq_bot_or_top with h₀|h₁
    · rw [← Ideal.map_mapₐ,h₀,Ideal.map_bot,codim_zero hd'] at h
      have hf : Module.Finite F (D ⧸ (⊥ : Ideal D)) := h
      have hz : trdeg F (D ⧸ (⊥ : Ideal D)) = 0 := trdeg_eq_zero
      rw [(AlgEquiv.quotientBot F D).trdeg_eq,hd'] at hz
      norm_num at hz
    rw [h₁,Ideal.map_top]
  exact (scheme_lower h (Or.inl ht)).symm

variable [IsDomain R] [IsDomain D]

theorem GraphRule.homotopy (hs : G.ε ∈ S.points) (hd : Motion.DimensionThree F D)
    (hd' : trdeg F D = 3) (hφ : GraphRule x.eval φ) (hψ : GraphRule y.eval ψ)
    (u : R →ₐ[F] D[X]) (h₀ : (evaluate F (0 : D)).comp u = x.eval)
    (h₁ : (evaluate F (1 : D)).comp u = y.eval) : φ = ψ := by
  apply ext_primes
  intro P
  obtain ⟨z,_,⟨he,hx,_,hx'⟩,⟨_,hy,_,hy'⟩⟩ :=
    ((proper_move x S hs hd P).both (proper_move y S hs hd P)).get
  let Q := movePrime (leftIso G z) P
  have bx : (codimThree F D).bound (Q.val.map x.eval) := by rw [codim_zero hd']; exact hx'
  have by' : (codimThree F D).bound (Q.val.map y.eval) := by rw [codim_zero hd']; exact hy'
  have hc : GraphCone x.eval Q.val := (fullCone_iff_bijective (F := F) _ _).mpr hx
  have hk : GraphCone y.eval Q.val := (fullCone_iff_bijective (F := F) _ _).mpr hy
  have hj := path_joined u Q.val (by rw [h₀]; exact hc.first) (by rw [h₁]; exact hk.first)
  rw [h₀,h₁] at hj
  rw [he,hφ Q hx bx,hψ Q hy by']
  exact scheme_joined hj bx by'

theorem GraphRule.no_contraction (hs : G.ε ∈ S.points) (hd : Motion.DimensionThree F D)
    (hd' : trdeg F D = 3) (hψ : GraphRule x.eval ψ) (hne : ψ ≠ 0)
    (c : R →ₐ[F] F) (u : R →ₐ[F] D[X])
    (h₀ : (evaluate F (0 : D)).comp u = (Algebra.ofId F D).comp c) :
    (evaluate F (1 : D)).comp u ≠ x.eval := by
  intro h₁
  exact hne (GraphRule.homotopy (x := ⟨(Algebra.ofId F D).comp c⟩)
    hs hd hd' (constant_rule hd' c) hψ u h₀ h₁).symm

#print axioms constant_rule
#print axioms GraphRule.homotopy
#print axioms GraphRule.no_contraction
#check @GraphRule.homotopy

end Homotopy

/-!
## The normal-cone pullback of Lemma 10.4 is nonzero

Use the constructed test itself. On its local cycle, the cone is the
whole bundle over the origin, so inverse bundle pullback gives one
copy of that rational point. Degree modulo two detects the result.
-/

section Detection

open AffineDivisor CharTwo CharTwo.AffineGroup CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped TensorProduct
attribute [local instance] tensor_finiteType
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
variable {D : Type} [CommRing D] [Algebra F D] {G : AffineGroup F R}
  [CharP F 2] [Algebra.FiniteType F R] [IsDomain R] [Algebra.FiniteType F D]
  {a b : F}

def originPrime (ha : a ≠ 0) (hb : b ≠ 0) : Component F (Three a b) := by
  refine ⟨originIdeal a b,RingHom.ker_isPrime _,?_⟩
  let _ := origin_finite a b
  rw [dimension_three ha hb,show trdeg F (Three a b ⧸ originIdeal a b) = 0 from
    trdeg_eq_zero,zero_add]

/-- Degree modulo two on the ordinary principal quotient, with its value
on every finite subscheme and on the prime representing the origin. -/
theorem ordinary_degree [Infinite F] (ha : a ≠ 0) (hb : b ≠ 0)
    (han : PurelyInsepQuadFormAniso a b) :
    ∃ δ : OrdinaryChow F (Three a b) →ₗ[ℤ] ZMod 2,
      (∀ I h, δ (schemeClass F I h) = finrank F (Three a b ⧸ I)) ∧
      δ (primeClass (originPrime ha hb)) = 1 := by
  obtain ⟨d,hd⟩ := degree_mod_two han
  obtain ⟨g,hg⟩ := zero_comparison (dimension_three ha hb)
  let δ := d.comp g.symm.toLinearMap
  have he (I : Ideal (Three a b)) (hi : (codimThree F (Three a b)).bound I) :
      δ (schemeClass F I hi) = finrank F (Three a b ⧸ I) := by
    have hm : Module.Finite F (Three a b ⧸ I) := by
      rw [codim_three ha hb] at hi
      exact hi
    rw [← hg I hm hi]
    exact (congrArg d (g.symm_apply_apply _)).trans (hd I hm)
  refine ⟨δ,he,?_⟩
  erw [← scheme_prime,he]
  change (finrank F (Three a b ⧸ originIdeal a b) : ZMod 2) = 1
  rw [origin_length,Nat.cast_one]

/-- All choices needed by the cone formula are provided. No Chow
homomorphism or intersection-theoretic agreement is assumed. -/
theorem gysin_exists [Infinite F] [IsDomain D] (hd : IntegralThree F D)
    (hd' : trdeg F D = 3) (x : G.Point D) (s : G.Smooth) (hv : DenseDirections G)
    {S : Paths F R} (hs : G.ε ∈ S.points) :
    ∃ e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D), IsProjection e ∧
      ∃ h : principal F R ≤ LinearMap.ker (coneCycleMap hd x s e),
        ConeRule hd x s e ((principal F R).liftQ (coneCycleMap hd x s e) h) := by
  let _ := (hd G.Q).1
  obtain ⟨e,he,_⟩ := bundle_iso (ι := G.Index) (hd G.Q).2 hd'
  obtain ⟨ψ,hψ,_⟩ := cone_rule_exists hd hd' x s hv he hs
  obtain ⟨h,hh⟩ := hψ.descends
  exact ⟨e,he,h,by rwa [hh]⟩

#print axioms ordinary_degree
#print axioms gysin_exists

/-- The complete closed-scheme formula, with a specified cycle going
to the origin with coefficient one and a prime witness to nonvanishing.
The normal bundle, cone, cycle map and quotient are fixed by definitions. -/
def ConeDetected (G : AffineGroup F R) (ha : a ≠ 0) (hb : b ≠ 0) : Prop :=
  let D := Three a b
  ∃ (ι : G.Involutions →ₐ[F] D) (s : G.Smooth) (hd : IntegralThree F D)
    (e : OrdinaryChow F D ≃ₗ[ℤ] OrdinaryChow F (G.Q ⊗[F] D)),
    let x : G.Point D := ⟨ι.comp (Inversion.restrict G.σ)⟩
    IsProjection e ∧
    ∃ hk : principal F R ≤ LinearMap.ker (coneCycleMap hd x s e),
      let ψ := (principal F R).liftQ (coneCycleMap hd x s e) hk
      ψ ≠ 0 ∧ ConeRule hd x s e ψ ∧ (∀ χ, ConeRule hd x s e χ → χ = ψ) ∧
      SamePullback x ψ ∧ DetectedPrime x.eval ∧
      (∀ (c : R →ₐ[F] F) (u : R →ₐ[F] D[X]),
        (evaluate F (0 : D)).comp u = (Algebra.ofId F D).comp c →
        (evaluate F (1 : D)).comp u ≠ x.eval) ∧
      ∃ (U V : Fin 4 → R) (hi : (codimThree F R).bound (testIdeal x U)),
        quad a b U V = 0 ∧ (∀ i, x.eval (U i) = universal a b i) ∧ x.eval (V 0) = 1 ∧
        (testIdeal x U).map x.eval = originIdeal a b ∧
        Function.Bijective (restrictedMap F (graphIdeal x.eval) (productIdeal F D (testIdeal x U))) ∧
        inBundle x s (testIdeal x U) = cylinder F G.Q (originIdeal a b) ∧
        ψ (schemeClass F (testIdeal x U) hi) = primeClass (originPrime ha hb) ∧
        primeClass (originPrime ha hb) ≠ 0

theorem detect_at_origin [Infinite F] (ha : a ≠ 0) (hb : b ≠ 0)
    (han : PurelyInsepQuadFormAniso a b) (s : G.Smooth) (hv : DenseDirections G)
    (hn : Normalization F R) {S : Paths F R} (hs : G.ε ∈ S.points)
    {x : G.Point (Three a b)} (hx : x^2 = 1) (U V : Fin 4 → R) (hq : quad a b U V = 0)
    (hu : ∀ i, x.eval (U i) = universal a b i) (hw : x.eval (V 0) = 1) :
    ConeDetected G ha hb := by
  let _ := three_domain ha hb
  let ι := G.involutionPoints.symm ⟨x,hx⟩
  have hd : IntegralThree F (Three a b) := fun A _ _ _ => product_dim A ha hb
  obtain ⟨e,he,hk,hψ⟩ := gysin_exists hd (dimension_three ha hb) x s hv hs
  let ψ := (principal F R).liftQ (coneCycleMap hd x s e) hk
  obtain ⟨hi,hf,hg,hc⟩ := test_geometry s hn ha hb hq hu hw
  let O := originPrime ha hb
  have ho : (codimThree F (Three a b)).bound (originIdeal a b) := Or.inr O.property.2.le
  have hval : ψ (schemeClass F (testIdeal x U) hi) = primeClass O :=
    (hψ.full he hi hg (hf.symm ▸ ho)).trans ((scheme_congr hf _ ho).trans (scheme_prime O))
  obtain ⟨δ,_,hδ⟩ := ordinary_degree ha hb han
  have hne : primeClass O ≠ 0 := by
    intro h
    exact zero_ne_one ((map_zero δ).symm.trans ((congrArg δ h.symm).trans hδ))
  have hψ' : ψ ≠ 0 := fun h => hne (hval.symm.trans (by rw [h,LinearMap.zero_apply]))
  have hm := enough_of_dimension x S hs hd.upper (dimension_three ha hb)
  exact ⟨ι,s,hd,e,he,hk,hψ',hψ,fun _ g => g.unique hψ,
    hψ.same_pullback (dimension_three ha hb) hv he hs,detected_prime hm (hψ.graph he) hψ',
    (hψ.graph he).no_contraction (x := x) hs hd.upper (dimension_three ha hb) hψ',
    U,V,hi,hq,hu,hw,hf,(fullCone_iff_bijective (F := F) _ _).mp hg,hc,hval,hne⟩

#print axioms detect_at_origin

open _root_.PhaseTwo.DerivedCover CharTwo.PhaseTwo.AC
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
variable {k : Type} [Field k] [Algebra k A] {H : AffineGroup k A}
  [IsAlgClosed k] [CharP k 2] [Algebra.FiniteType k A] {T : H.Flag} {d : T.Data}

/-- Lemma 10.4 with ordinary principal-divisor quotients and the explicit
graph-cone formula. The assumptions agree with lemma10_4_prime. -/
theorem lemma10_4_cone (hs : Semisimple H) (hc : SimplyConnected H) (h : SmallDiagram d) :
    let E := Imperfect k
    let D := Three (parameter k 0) (parameter k 1)
    let _ : Algebra.FiniteType E (E ⊗[k] A) := Algebra.FiniteType.baseChange E
    let _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
    let _ : IsDomain (E ⊗[k] A) := (hs.reductive.extendField E).domain
    Algebra.FiniteType E D ∧ IsDomain D ∧ Rep.InfSmooth E D ∧ trdeg E D = 3 ∧
    (∀ (L : Type) [Field L] [Algebra E L] [IsAlgClosed L],
      Nonempty ((L ⊗[E] D) ≃ₐ[L] MvPolynomial (Fin 3) L)) ∧
    ConeDetected (H.extendField E) (parameter_ne k 0) (parameter_ne k 1) := by
  let := hs.reductive.domain
  let E := Imperfect k
  let : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
  let : Infinite E := Infinite.of_injective _ (algebraMap k E).injective
  let : Algebra.FiniteType E (E ⊗[k] A) := Algebra.FiniteType.baseChange E
  let := (hs.reductive.extendField E).domain
  have ha := parameter_ne k 0
  have hb := parameter_ne k 1
  refine ⟨inferInstance,three_domain ha hb,three_smooth _ _,dimension_three ha hb,
    (fun L _ _ _ => split_three L ha hb),?_⟩
  obtain ⟨rank,nd⟩ := root_structure k H hs.reductive T d
  obtain ⟨S,hS⟩ := paths E hs (rank.rootGroups nd)
  obtain ⟨t⟩ := small_test hs.reductive h
    (ManuscriptLate.Blocks.saturated (ManuscriptNormal.coordinates hs hc d).surjective)
  let D := Three (parameter k 0) (parameter k 1)
  let x := (H.restrictPoint E D).symm t.x
  have hx : x ^ 2 = 1 := by
    unfold x
    rw [← map_pow,t.involution,map_one]
  have he : x.eval = values E t.x := by
    apply Scalar.ext
    intro y
    unfold x
    rw [H.restrictPoint_symm_one,values_tmul,map_one,one_mul]
  exact detect_at_origin ha hb (ratFunc2_purelyInsepQuadFormAniso k)
    (hs.reductive.extendField E).smooth (dense_extended E hs hc d)
    (normalization E) hS hx t.u t.v t.singular
    (fun i => by rw [he,t.transverse]) (by rw [he,t.regular])

#check @lemma10_4_cone
#print axioms lemma10_4_cone

end Detection

#print IsProjection
#print inBundle
#print coneClass
#print coneCycleMap
#print ConeRule
#print SamePullback
#print ConeDetected
#check @pullback_iff_cone_rule
#check @onPrimes_iff_cone_rule
#check @cone_descends
#check @test_geometry

end
end PhaseTwo.ManuscriptChow.GraphPullback
