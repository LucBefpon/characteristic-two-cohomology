import Char2AtlasLocal
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-!
A comparison on *every* open of the spectrum with dependent functions into
mathlib's LocalizedModule which locally have one common numerator and
denominator, as in Mathlib/AlgebraicGeometry/StructureSheaf.lean, lines 74–111.
No categorical sheaf imports are used here.
-/
namespace Char2Atlas
open TopologicalSpace PrimeSpectrum
open PhaseTwo.ManuscriptEmbedding.Atlas
noncomputable section
set_option autoImplicit false

variable {K E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {T : Subalgebra K E} {L : Y → Subalgebra K E}

abbrev Fibre (p : PrimeSpectrum T) := LocalizedModule p.asIdeal.primeCompl T

set_option backward.isDefEq.respectTransparency false in
theorem fibreLoc (p : PrimeSpectrum T) : IsLocalization p.asIdeal.primeCompl (Fibre p) :=
  (isLocalizedModule_iff_isLocalization' _ _).mp
    (inferInstanceAs (IsLocalizedModule p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl T)))

attribute [local instance] fibreLoc

theorem unitsToField (p : PrimeSpectrum T) (s : p.asIdeal.primeCompl) :
    IsUnit (T.val.toRingHom s.val) :=
  isUnit_iff_ne_zero.mpr (ne_zero_of_avoids (P := p.asIdeal) s.property)

def toField (p : PrimeSpectrum T) : Fibre p →+* E :=
  IsLocalization.lift (unitsToField p)

theorem toField_inj (p : PrimeSpectrum T) : Function.Injective (toField p) := by
  apply (IsLocalization.lift_injective_iff (unitsToField p)).mpr
  intro x y
  constructor
  · intro e
    exact (IsLocalization.injective (Fibre p) p.asIdeal.primeCompl_le_nonZeroDivisors e) ▸ rfl
  · intro e
    exact congrArg (algebraMap T (Fibre p)) (Subtype.ext e)

theorem toField_mk (p : PrimeSpectrum T) (a b : T) (hb : b ∉ p.asIdeal) (z : E) :
    toField p (LocalizedModule.mk a ⟨b, hb⟩) = z ↔ z * (b : E) = a := by
  let v : p.asIdeal.primeCompl := ⟨b, hb⟩
  have hm : LocalizedModule.mk a v = IsLocalization.mk' (Fibre p) a v := by
    rw [IsLocalizedModule.mk_eq_mk', IsLocalization.mk'_eq_mk']
    rfl
  rw [hm, toField, IsLocalization.lift_mk'_spec, eq_comm, mul_comm]
  rfl

theorem toField_eq (p : PrimeSpectrum T) (a b : T) (hb : b ∉ p.asIdeal) (z : Fibre p) :
    z = LocalizedModule.mk a ⟨b, hb⟩ ↔ toField p z * (b : E) = a := by
  rw [← toField_mk p a b hb, (toField_inj p).eq_iff, eq_comm]

theorem toField_image (p : PrimeSpectrum T) (z : E) :
    (∃ w : Fibre p, toField p w = z) ↔ Germ p.asIdeal z := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using LocalizedModule.induction_on with
    | _ a b => exact ⟨b.val, a, b.property, (toField_eq p a b.val b.property _).mp rfl⟩
  · rintro ⟨b, a, hb, he⟩
    exact ⟨_, (toField_mk p a b hb z).mpr he⟩

/-- This uses literal equality in each prime localization. -/
def LocallyFraction {V : Opens (PrimeSpectrum T)} (f : ∀ p : V, Fibre p.val) : Prop :=
  ∀ x : V, ∃ (W : Opens (PrimeSpectrum T)) (_ : x.val ∈ W) (i : W ≤ V) (a b : T),
    ∀ y : W, ∃ hb : b ∉ y.val.asIdeal,
      f (Opens.inclusion i y) = LocalizedModule.mk a ⟨b, hb⟩

namespace Affine
variable (c : Affine L T) (V : Opens (PrimeSpectrum T))

def param : V ≃ c.image V := Equiv.ofBijective
  (fun p : V => (⟨c.pt p.val, c.mem_image.mpr p.property⟩ : c.image V)) (by
    constructor
    · intro p q e
      exact Subtype.ext (c.emb.injective (congrArg Subtype.val e))
    · rintro ⟨x, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩)

def fieldValues : (∀ p : V, Fibre p.val) →+* (c.image V → E) where
  toFun f y := toField _ (f ((c.param V).symm y))
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem fieldValues_apply (f : ∀ p : V, Fibre p.val) (x : V) :
    c.fieldValues V f (c.param V x) = toField _ (f x) :=
  congrArg (fun p : V => toField _ (f p)) ((c.param V).symm_apply_apply x)

theorem image_mono {W V : Opens (PrimeSpectrum T)} (h : W ≤ V) : c.image W ≤ c.image V := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨p, h hp, rfl⟩

theorem locallyFraction_iff (f : ∀ p : V, Fibre p.val) :
    LocallyFraction f ↔ c.fieldValues V f ∈ sections L (c.image V) := by
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨p, rfl⟩ := (c.param V).surjective x
      obtain ⟨W, hp, hi, a, b, he⟩ := h p
      refine ⟨c.image W, c.mem_image.mpr hp, c.image_mono hi, ?_⟩
      intro y hy
      obtain ⟨q, rfl⟩ := (c.param V).surjective y
      obtain ⟨hb, hq⟩ := he ⟨q.val, c.mem_image.mp hy⟩
      obtain ⟨hb', hp'⟩ := he ⟨p.val, hp⟩
      rw [fieldValues_apply, fieldValues_apply]
      apply mul_right_cancel₀ (ne_zero_of_avoids (P := q.val.asIdeal) hb)
      exact ((toField_eq _ _ _ hb _).mp hq).trans ((toField_eq _ _ _ hb' _).mp hp').symm
    · intro x
      obtain ⟨p, rfl⟩ := (c.param V).surjective x
      rw [fieldValues_apply]
      exact (c.localRing p.val _).mpr ((toField_image _ _).mp ⟨f p, rfl⟩)
  · intro h p
    let s : Sec L (c.image V) := ⟨_, h⟩
    obtain ⟨b, a, hb, he⟩ := (c.localRing p.val _).mp (sec_mem s (c.param V p))
    refine ⟨V ⊓ basicOpen b, ⟨p.property, hb⟩, inf_le_left, a, b, fun q => ⟨q.property.2, ?_⟩⟩
    let r := Opens.inclusion (inf_le_left : V ⊓ basicOpen b ≤ V) q
    apply (toField_eq q.val a b q.property.2 (f r)).mpr
    have ev : toField q.val (f r) = s.val (c.param V r) := (c.fieldValues_apply V f r).symm
    exact (congrArg (· * (b : E)) (ev.trans (c.constant s (p := r.val) (q := p.val)
      (c.mem_image.mpr r.property) (c.mem_image.mpr p.property)))).trans he

/-- A subring with membership characterized by the local fraction predicate. -/
def fractions : Subring (∀ p : V, Fibre p.val) :=
  (sections L (c.image V)).toSubring.comap (c.fieldValues V)

theorem mem_fractions (f : ∀ p : V, Fibre p.val) :
    f ∈ c.fractions V ↔ LocallyFraction f := (c.locallyFraction_iff V f).symm

def toSections : c.fractions V →+* Sec L (c.image V) where
  toFun f := ⟨c.fieldValues V f.val, f.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem toSections_bijective : Function.Bijective (c.toSections V) := by
  constructor
  · intro f g e
    apply Subtype.ext
    funext p
    apply toField_inj
    rw [← c.fieldValues_apply V f.val, ← c.fieldValues_apply V g.val]
    exact congrArg (fun s : Sec L (c.image V) => s.val (c.param V p)) e
  · intro s
    have hv (p : V) : ∃ z : Fibre p.val, toField p.val z = s.val (c.param V p) :=
      (toField_image _ _).mpr ((c.localRing p.val _).mp (sec_mem s (c.param V p)))
    choose f hf using hv
    have he : c.fieldValues V f = s.val := by
      funext x
      obtain ⟨p, rfl⟩ := (c.param V).surjective x
      exact (c.fieldValues_apply V f p).trans (hf p)
    have hm : c.fieldValues V f ∈ sections L (c.image V) := he.symm ▸ s.property
    exact ⟨⟨f, hm⟩, Subtype.ext he⟩

def fractionEquiv : c.fractions V ≃+* Sec L (c.image V) :=
  RingEquiv.ofBijective (c.toSections V) (c.toSections_bijective V)

theorem fractionEquiv_apply (f : c.fractions V) (x : V) :
    (c.fractionEquiv V f).val (c.param V x) = toField _ (f.val x) :=
  c.fieldValues_apply V _ _

theorem fractionEquiv_restrict {W : Opens (PrimeSpectrum T)} (h : W ≤ V)
    (f : c.fractions V) (x : W) :
    ((c.fractionEquiv W).symm (restrict (c.image_mono h) (c.fractionEquiv V f))).val x =
      f.val (Opens.inclusion h x) := by
  apply toField_inj
  rw [← c.fractionEquiv_apply, RingEquiv.apply_symm_apply]
  exact c.fractionEquiv_apply V f (Opens.inclusion h x)

end Affine
end
end Char2Atlas
