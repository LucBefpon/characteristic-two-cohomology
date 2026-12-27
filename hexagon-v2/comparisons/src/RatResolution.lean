import RatComplex
import CharTwo.BarAlternateRational

/-!
# Degreewise fixed vectors of injective resolutions

For the trivial representation, use the supplied sequence itself,
without identifying its terms with internal summands by definition.
The comparison to the release's direct sum is induced by the actual
summand inclusions.
-/

noncomputable section
namespace CharTwo.RatCoh
open AffineGroup Bar.Alternate Bar.FiniteGroup Bar.Resolution
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

/-- The cohomology is taken *after* restricting each differential to fixed vectors. -/
abbrev fixedCpx [Module.Finite K A] (obj : ℕ → Rep G)
    (d : ∀ n, Mor (obj n) (obj (n+1))) (sq : ∀ n x, d (n+1) (d n x) = 0) : Cpx K where
  V n := fixed (obj n)
  d n := fixedMap (d n)
  sq n x := Subtype.ext (sq n x.val)

/-- Ordinary injective resolutions, now allowing any coefficient object. -/
structure IRes (X : Rep G) where
  obj : ℕ → Rep G
  j : Mor X (obj 0)
  d : ∀ n, Mor (obj n) (obj (n+1))
  mono : Function.Injective j
  exact₀ : LinearMap.range j = LinearMap.ker (d 0)
  exact : ∀ n, LinearMap.range (d n) = LinearMap.ker (d (n+1))
  inj : ∀ n, IsInjective G (obj n).rep

namespace IRes
variable {X : Rep G} (I : IRes X)

theorem sq (n : ℕ) (x : (I.obj n).space) : I.d (n+1) (I.d n x) = 0 :=
  LinearMap.mem_ker.mp ((I.exact n) ▸ LinearMap.mem_range_self (I.d n) x)

theorem dj (x : X.space) : I.d 0 (I.j x) = 0 :=
  LinearMap.mem_ker.mp (I.exact₀ ▸ LinearMap.mem_range_self I.j x)

variable [Module.Finite K A]

abbrev inv := fixedCpx I.obj I.d I.sq

/-- The zeroth comparison is induced by the given augmented injection. -/
def zeroMap : fixed X →ₗ[K] I.inv.H 0 :=
  (I.inv.cls 0).comp ((fixedMap I.j).codRestrict (I.inv.Z 0) fun x =>
    LinearMap.mem_ker.mpr (Subtype.ext (I.dj x.val)))

theorem zero_bijective : Function.Bijective I.zeroMap := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := (I.inv.cls_zero₀ _).mp hx
    exact (fixedMap_injective I.j I.mono) ((congrArg Subtype.val h).trans (map_zero _).symm)
  · intro y
    obtain ⟨z, rfl⟩ := I.inv.onto 0 y
    have hz : I.d 0 z.val.val = 0 := congrArg Subtype.val (I.inv.closed z)
    obtain ⟨x, hx⟩ := (show z.val.val ∈ LinearMap.range I.j by
      rw [I.exact₀]; exact LinearMap.mem_ker.mpr hz)
    have h : x ∈ fixed X := by
      apply (fixed_iff X _).mpr
      intro a
      apply I.mono
      rw [map_smul, I.j.map_smul_of_tower, hx, (fixed_iff _ _).mp z.val.property]
    refine ⟨⟨x, h⟩, congrArg (I.inv.cls 0) (Subtype.ext (Subtype.ext hx))⟩

def degreeZero : fixed X ≃ₗ[K] I.inv.H 0 :=
  LinearEquiv.ofBijective I.zeroMap I.zero_bijective

/-- For the trivial coefficient these are exactly the input data of
the arbitrary-resolution theorem in the release. -/
def trivialTerms (T : IRes (unitRep G)) : RationalTerms G where
  obj := T.obj
  start := T.j.restrictScalars K
  d n := (T.d n).restrictScalars K
  start_rep := mor_intertwines T.j
  d_rep n := mor_intertwines (T.d n)
  mono := T.mono
  exact₀ := by
    ext x
    exact SetLike.ext_iff.mp T.exact₀ x
  exact n := by
    ext x
    exact SetLike.ext_iff.mp (T.exact n) x
  injective := T.inj

end IRes

variable [Module.Finite K A]

namespace TermsFixed
variable (J : RationalTerms G)

theorem sq (n : ℕ) (x : (J.obj n).space) : J.step (n+1) (J.step n x) = 0 :=
  show J.d (n+1) (J.d n x) = 0 from
    LinearMap.mem_ker.mp ((J.exact n) ▸ LinearMap.mem_range_self (J.d n) x)

abbrev inv := fixedCpx J.obj J.step (sq J)

local notation "ε" => Dual.augmentation G

def toCycles (n : ℕ) : (inv J).Z n →ₗ[K] J.model.Z n where
  toFun z := ⟨(J.terms.incl n).comp (vectorHom (J.obj n) z.val),
    fun c => J.terms.incl_mem n _, fun c => by
      change J.model.d (J.inclusion n (vectorHom (J.obj n) z.val c)) = 0
      rw [J.inclusion_d]
      have hz : J.d n z.val.val = 0 := congrArg Subtype.val ((inv J).closed z)
      rw [vectorHom_apply, map_smul, hz, smul_zero, map_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    change J.inclusion n (vectorHom _ (x.val + y.val) c) =
      J.inclusion n (vectorHom _ x.val c) + J.inclusion n (vectorHom _ y.val c)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' a x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro c
    change J.inclusion n (vectorHom _ (a • x.val) c) = a • J.inclusion n (vectorHom _ x.val c)
    rw [map_smul, LinearMap.smul_apply, map_smul]

theorem toCycles_apply {n : ℕ} (z : (inv J).Z n) (c : Ground ε) :
    (toCycles J n z).val c = J.inclusion n (val ε c • z.val.val) := rfl

theorem toCycles_one {n : ℕ} (z : (inv J).Z n) :
    (toCycles J n z).val (generator ε) = J.inclusion n z.val.val := by
  rw [toCycles_apply, val_generator, one_smul]

theorem toCycles_bijective (n : ℕ) : Function.Bijective (toCycles J n) := by
  constructor
  · intro z w h
    have he := congrArg (fun t : J.model.Z n => t.val (generator ε)) h
    change (toCycles J n z).val _ = (toCycles J n w).val _ at he
    rw [toCycles_one, toCycles_one] at he
    exact Subtype.ext (Subtype.ext (J.inclusion_injective n he))
  · intro z
    let f : Ground ε →ₗ[G.Dual] (J.obj n).space := (J.terms.coord n).comp z.val
    let x := (vectorHom (J.obj n)).symm f
    have e (c : Ground ε) : J.terms.incl n (vectorHom _ x c) = z.val c := by
      rw [show vectorHom _ x = f from (vectorHom _).apply_symm_apply _]
      change J.terms.incl n (J.terms.coord n (z.val c)) = _
      obtain ⟨y, hy⟩ := z.property.1 c
      rw [← hy, J.terms.coord_incl]
    have hx : J.d n x.val = 0 := by
      apply J.inclusion_injective (n+1)
      rw [map_zero, ← J.inclusion_d, ← vectorHom_one (J.obj n) x]
      exact (congrArg J.model.d (e _)).trans (z.property.2 _)
    exact ⟨⟨x, LinearMap.mem_ker.mpr (Subtype.ext hx)⟩, Subtype.ext (LinearMap.ext e)⟩

def cycles (n : ℕ) : (inv J).Z n ≃ₗ[K] J.model.Z n :=
  LinearEquiv.ofBijective (toCycles J n) (toCycles_bijective J n)

theorem boundaries (n : ℕ) :
    ((inv J).B n).map (cycles J n).toLinearMap = J.model.B n := by
  cases n with
  | zero =>
    rw [Cpx.B, Submodule.map_bot]
    exact le_antisymm bot_le fun z hz => (J.model.mem_B_zero z).mp hz
  | succ n =>
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      apply (J.model.mem_B_succ n _).mpr
      let z := vectorHom (J.obj n) x
      refine ⟨((J.terms.incl n).comp z).codRestrict _ (fun c => J.terms.incl_mem n _), ?_⟩
      intro c
      change J.model.d (J.inclusion n (val ε c • x.val)) =
        J.inclusion (n+1) (val ε c • J.d n x.val)
      rw [J.inclusion_d, map_smul]
    · intro z hz
      obtain ⟨w, hw⟩ := (J.model.mem_B_succ n _).mp hz
      let f : Ground ε →ₗ[G.Dual] (J.obj n).space :=
        (J.terms.coord n).comp ((J.model.term n).subtype.comp w)
      let x := (vectorHom (J.obj n)).symm f
      refine ⟨(inv J).cob n x, ⟨x, rfl⟩, Subtype.ext (LinearMap.ext fun c => ?_)⟩
      change J.inclusion (n+1) (val ε c • J.d n x.val) = z.val c
      rw [← map_smul, ← J.inclusion_d, ← hw c]
      apply congrArg J.model.d
      change J.inclusion n (vectorHom _ x c) = (w c).val
      rw [show vectorHom _ x = f from (vectorHom _).apply_symm_apply _]
      change J.terms.incl n (J.terms.coord n (w c).val) = _
      obtain ⟨y, hy⟩ := (w c).property
      rw [← hy, J.terms.coord_incl]

/-- The comparison uses no choice of resolutions or lift of cocycles. -/
def homCohomology (n : ℕ) : (inv J).H n ≃ₗ[K] J.model.Cohomology n :=
  Submodule.Quotient.equiv _ _ (cycles J n) (boundaries J n)

theorem homCohomology_cls {n : ℕ} (z : (inv J).Z n) :
    homCohomology J n ((inv J).cls n z) = J.model.classOf n (toCycles J n z) := rfl

end TermsFixed
end CharTwo.RatCoh
