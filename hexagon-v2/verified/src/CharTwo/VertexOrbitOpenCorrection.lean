import CharTwo.VertexOrbitOpenQuotient
import CharTwo.LocalSmoothUniversal

/-!
# Correcting a lift over an open subscheme

A lift from the first infinitesimal neighborhood suffices, provided
the correction ideal covers the image of the test point. We prove
the patching statement for arbitrary square-zero test extensions.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open Local.Thickening
variable {u : S →ₐ[K] T} (hu : Function.Surjective u) (hz : Small u)

include hu hz in
theorem detect_top {J : Ideal S} (hj : Ideal.map u J = ⊤) : J = ⊤ := by
  obtain ⟨s,hs,he⟩ := (Ideal.mem_map_iff_of_surjective u hu).mp ((Ideal.eq_top_iff_one _).mp hj)
  have h : u (1-s) = 0 := by rw [map_sub,map_one,he,sub_self]
  have hn : IsNilpotent (1-s) := ⟨2,by rw [sq];exact hz _ _ h h⟩
  exact J.eq_top_of_isUnit_mem hs (by simpa only [sub_sub_cancel] using hn.isUnit_one_sub)

include hu hz in
theorem detect_open {p : B →ₐ[K] S} {U : Set B} (hp : Covers (u.comp p) U) :
    Covers p U := by
  apply detect_top hu hz
  rw [Ideal.map_span,Set.image_image]
  exact hp

/-- Multipliers of corrections to a map w with respect to a surjection r. -/
def corrections (hz : Small u) (r : A →ₐ[K] B) (w : A →ₐ[K] S) : Ideal S where
  carrier := {s | ∃ t : A →ₐ[K] S, (∀ a, u (t a) = u (w a)) ∧
    ∀ a, r a = 0 → t a = (1-s)*w a}
  zero_mem' := ⟨w,fun _ => rfl,fun _ _ => by rw [sub_zero,one_mul]⟩
  add_mem' := by
    rintro s v ⟨g,hg,he⟩ ⟨f,hf,hb⟩
    refine ⟨Local.Thickening.affine hz g f w (fun a => (hf a).trans (hg a).symm)
      (fun a => (hg a).symm) 1,fun a => (affine_mod _ _ _ _ _ _ _ _).trans (hg a),?_⟩
    intro a ha
    rw [affine_value,he _ ha,hb _ ha]
    ring
  smul_mem' := by
    rintro s v ⟨g,hg,he⟩
    refine ⟨Local.Thickening.affine hz w g w hg (fun _ => rfl) s,
      fun _ => affine_mod _ _ _ _ _ _ _ _,?_⟩
    intro a ha
    rw [affine_value,he _ ha,smul_eq_mul]
    ring

include hu hz in
theorem correct {r : A →ₐ[K] B} (hr : Function.Surjective r) (hr' : Small r)
    (w : A →ₐ[K] S) (p : B →ₐ[K] T) (hw : ∀ a, u (w a) = p (r a))
    (hp : Covers p (r '' (good hr' : Set A))) :
    ∃ q : B →ₐ[K] S, u.comp q = p := by
  have hh : corrections hz r w = ⊤ := by
    apply detect_top hu hz
    apply top_unique
    rw [←show Ideal.span (p '' (r '' (good hr' : Set A))) = ⊤ from hp]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨a,⟨g,hg,he⟩,rfl⟩,rfl⟩
    rw [←hw]
    apply Ideal.mem_map_of_mem
    refine ⟨w.comp g,?_,?_⟩
    · intro a
      rw [AlgHom.comp_apply,hw,hg,hw]
    intro x hx
    rw [AlgHom.comp_apply,he x hx,map_mul,map_sub,map_one]
  obtain ⟨t,ht,hk⟩ := (Ideal.eq_top_iff_one _).mp hh
  have hker : RingHom.ker r.toRingHom ≤ RingHom.ker t.toRingHom := by
    intro x hx
    change t x = 0
    rw [hk _ hx,sub_self,zero_mul]
  refine ⟨r.liftOfSurjective hr t hker,AlgHom.ext fun b => ?_⟩
  obtain ⟨a,rfl⟩ := hr b
  rw [AlgHom.comp_apply,AlgHom.liftOfSurjective_apply,ht,hw]

end
end CharTwo.OrbitOpen
