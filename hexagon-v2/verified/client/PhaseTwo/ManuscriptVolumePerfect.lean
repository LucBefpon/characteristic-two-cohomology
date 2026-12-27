import PhaseTwo.ManuscriptVolumeMultiple

/-!
# The relative canonical module for the finite height-one extension
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
    [IsDomain B] [IsDomain R] [Algebra R E] [IsFractionRing R E]
    [Algebra B K] [IsFractionRing B K] [Algebra B E] [IsScalarTower B R E]
    [IsScalarTower B K E]

/-- The linear functional induces an isomorphism from the algebra
to its full relative dual by multiplication. -/
def Perfect (t : R →ₗ[B] B) : Prop :=
  ∀ g : R →ₗ[B] B, ∃! a : R, ∀ z, t (a*z) = g z

variable [Fintype ι] {J : (ι → R) → R} {x : ι → R}

omit [IsDomain B] in
theorem Frames.separate (f : Frames K E J) (hs : Squares B R) (hx : J x ≠ 0)
    {u v : R} (h : ∀ a : R, f.localTrace x (algebraMap R E (u*a)) =
      f.localTrace x (algebraMap R E (v*a))) : u = v := by
  apply IsFractionRing.injective R E
  apply f.unique hx
  intro z
  obtain ⟨a,b,hb,ha⟩ := hs.present z
  have hn := (map_ne_zero_iff _ (base_inj (K := K) (B := B) (E := E))).mpr hb
  apply mul_left_cancel₀ hn
  rw [←base_scale,←base_scale,mul_left_comm _ (algebraMap R E u),
    mul_left_comm _ (algebraMap R E v),ha,←map_mul,←map_mul,h]

theorem Frames.perfect [IsIntegrallyClosed B] [CharP E 2]
    {k : Type} [Field k] [Infinite k] [Algebra k R]
    (f : Frames K E J) (hm : AffineIn k J)
    (hc : Covered E J) (hs : Squares B R) (hx : J x ≠ 0) :
    ∃ t : R →ₗ[B] B, Perfect t ∧
      ∀ a, algebraMap B E (t a) = f.localTrace x (algebraMap R E a) := by
  have h (a : R) := values hs (f.constant hx (algebraMap R E a)) (f.regular hm hc hx a)
  obtain ⟨t,ht⟩ := restrict_linear _ h
  refine ⟨t,fun g => ?_,ht⟩
  obtain ⟨u,hu,hk⟩ := extend_dual (K := K) (E := E) hs g
  have hi (a : R) : u (algebraMap R E a) ∈ Set.range (algebraMap R E) :=
    ⟨algebraMap B R (g a),by rw [hu,←IsScalarTower.algebraMap_apply B R E]⟩
  obtain ⟨a,ha⟩ := f.regular_multiple hm hc hx u hk hi
  have he (z : R) : t (a*z) = g z := by
    apply base_inj (K := K) (B := B) (E := E)
    rw [ht,map_mul,ha,hu]
  refine ⟨a,he,fun v hv => f.separate hs hx ?_⟩
  intro z
  rw [←ht,←ht,hv z,he]

end
end PhaseTwo.ManuscriptVolume
