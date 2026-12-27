import SpringerAffineOpens

/-!
# Local frames of a fractional ideal

The principal-open ring is a localization in the sense of IsLocalization.
On every smaller open the same local generator acts by multiplication.
There is no choice of a finite atlas or extra local freeness hypothesis.
-/
noncomputable section
namespace SpringerAffine
open PrimeSpectrum TopologicalSpace
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Grading
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000

variable {R : Type} [CommRing R] [IsDomain R] {U V W : Open R} {p : Space R}
    {I J : Submodule R (F R)} {x y : F R} {f : R}

theorem cancel (h : U ≤ basicOpen f) (hx : f • x ∈ On I U) : x ∈ On I U := by
  intro p hp
  obtain ⟨a,ha,he⟩ := hx p hp
  exact ⟨a*f,away_mul ha (h hp),by rwa [mul_smul]⟩

def regularRing (U : Open R) : Subalgebra R (F R) where
  carrier := Regular U
  add_mem' := (Regular U).add_mem
  zero_mem' := (Regular U).zero_mem
  mul_mem' := reg_mul
  one_mem' := regular_one U
  algebraMap_mem' a := constant U (Submodule.mem_one.mpr ⟨a,rfl⟩)

theorem localization (hf : f ≠ 0) : IsLocalization.Away f (regularRing (basicOpen f)) := by
  let T := regularRing (basicOpen f)
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr hf
  refine IsLocalization.Away.mk f ?_ ?_ ?_
  · have hi : (algebraMap R (F R) f)⁻¹ ∈ Regular (basicOpen f) := by
      apply cancel le_rfl
      rw [Algebra.smul_def,mul_inv_cancel₀ hn]
      exact regular_one _
    let u : T := ⟨_,hi⟩
    have hu : algebraMap R T f * u = 1 := Subtype.ext (mul_inv_cancel₀ hn)
    exact ⟨⟨_,u,hu,(mul_comm _ _).trans hu⟩,rfl⟩
  · intro z
    obtain ⟨n,hn⟩ := (on_basic (I := 1) (x := z.val) (f := f)).mp z.property
    obtain ⟨a,ha⟩ := Submodule.mem_one.mp hn
    refine ⟨n,a,Subtype.ext ?_⟩
    change z.val * (algebraMap R (F R) f)^n = algebraMap R (F R) a
    rw [ha,Algebra.smul_def,map_pow,mul_comm]
  intro a b hab
  have he : algebraMap R (F R) a = algebraMap R (F R) b := congrArg Subtype.val hab
  exact ⟨0,by rw [IsFractionRing.injective R _ he]⟩

/-- A local basis on U, in rational coordinates. -/
def Frame (S : Open R → Submodule R (F R)) (U : Open R) (x : F R) : Prop :=
  x ≠ 0 ∧ ∀ ⦃V : Open R⦄, V ≤ U → ∀ z : F R, z ∈ Regular V ↔ z*x ∈ S V

theorem Frame.mem {S : Open R → Submodule R (F R)} (a : Frame S U x) (h : V ≤ U) : x ∈ S V := by
  simpa only [one_mul] using (a.2 h 1).mp (regular_one V)

theorem Frame.iff_div {S : Open R → Submodule R (F R)} (a : Frame S U x) (h : V ≤ U) :
    y ∈ S V ↔ y / x ∈ Regular V := by
  rw [a.2 h,div_mul_cancel₀ _ a.1]

theorem frame_at (h : I*J = 1) (p : Space R) :
    ∃ (f : R) (_ : f ∉ p.asIdeal) (x : F R), x ∈ I ∧ Frame (On I) (basicOpen f) x := by
  obtain ⟨x,y,hxy⟩ := pair_nonzero h (Ideal.Quotient.mk p.asIdeal)
  let f := pair h x y
  have hf : f ∉ p.asIdeal := fun he => hxy (Ideal.Quotient.eq_zero_iff_mem.mpr he)
  have hm : algebraMap R (F R) f = x.val * y.val := pair_map h x y
  have hn : x.val * y.val ≠ 0 := hm ▸ (map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr
    (nz hf)
  refine ⟨f,hf,x.val,x.property,left_ne_zero_of_mul hn,?_⟩
  intro V hv z
  refine ⟨fun hz => reg_mul hz (constant V x.property),fun hz => ?_⟩
  have he := on_mul hz (constant V y.property)
  rw [h,mul_assoc,← hm,mul_comm,← Algebra.smul_def] at he
  exact cancel hv he

/-- A sheaf of fractional submodules with pointwise local frames.
The membership rule on the empty open is vacuous. -/
structure Fractional (R : Type) [CommRing R] [IsDomain R] where
  space : Open R → Submodule R (F R)
  shrink : ∀ ⦃U V⦄, V ≤ U → space U ≤ space V
  assemble : ∀ ⦃U x⦄, (∀ p ∈ U, ∃ V : Open R, p ∈ V ∧ V ≤ U ∧ x ∈ space V) → x ∈ space U
  chart : ∀ p : Space R, ∃ U : Open R, p ∈ U ∧ ∃ x : F R, Frame space U x

def fromIdeal (I : FractionUnits R) : Fractional R where
  space := On I.val
  shrink := fun _ _ h => restrict h
  assemble := by
    intro U x h p hp
    obtain ⟨V,hp',_,hx⟩ := h p hp
    exact hx p hp'
  chart p := by
    obtain ⟨f,hf,x,_,hx⟩ := frame_at I.mul_inv p
    exact ⟨basicOpen f,hf,x,hx⟩

#print axioms localization
#print axioms frame_at
#print axioms fromIdeal
end SpringerAffine
