import SpringerMixedForms
import SpringerExterior

/-!
# From alternating multiderivations to exterior forms

Repeated arguments vanish first for exact differentials with all other
slots arbitrary. Polarization on exact differentials then propagates
vanishing to their span. This also works for rings of characteristic two.
-/
noncomputable section
namespace SpringerDifferentials
open Function PhaseTwo.ManuscriptPicard PhaseTwo.ManuscriptVolume
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
variable {ι K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem slot_zero (F : (ι → Ω K R) →ₘₗ[R] R) (x : ι → Ω K R) (i : ι)
    (h : ∀ a, F (update x i (d K R a)) = 0) : ∀ w, F (update x i w) = 0 := by
  have he : F.toLinearMap x i = 0 := gen_ext (relations K R) h
  intro w
  exact DFunLike.congr_fun he w

theorem zero_on_d [Fintype ι] (F : (ι → Ω K R) →ₘₗ[R] R)
    (h : ∀ a, F (d K R ∘ a) = 0) : ∀ x, F x = 0 :=
  by_slots (d K R) (fun x => F x = 0) h (slot_zero F)

theorem repeat_on_d [Fintype ι] (F : (ι → Ω K R) →ₘₗ[R] R)
    {J : (ι → R) → R} (h : Jacobian K J) (hf : ∀ a, F (d K R ∘ a) = J a)
    {i j : ι} (hij : i ≠ j) (a : R) :
    ∀ x, F (update (update x i (d K R a)) j (d K R a)) = 0 := by
  apply by_slots (d K R)
  · intro x
    rw [←comp_update,←comp_update,hf,update_comm hij]
    have e := h.repeat' (update x j a) i j hij
    rwa [update_self] at e
  intro x k ih w
  by_cases e : k = i
  · subst k
    simpa only [update_idem] using ih a
  by_cases e' : k = j
  · subst k
    simpa only [update_comm hij.symm,update_idem] using ih a
  rw [update_comm e,update_comm e']
  apply slot_zero
  intro b
  have t := ih b
  rwa [update_comm e,update_comm e'] at t

theorem diagonal (B : Ω K R → Ω K R → R)
    (ha : ∀ u v w, B (u+v) w = B u w + B v w)
    (hb : ∀ u v w, B u (v+w) = B u v + B u w)
    (hc : ∀ (r : R) u v, B (r • u) v = r * B u v)
    (hd : ∀ (r : R) u v, B u (r • v) = r * B u v)
    (he : ∀ a, B (d K R a) (d K R a) = 0) (w : Ω K R) :
    B w w = 0 := by
  have hz (u : Ω K R) : B 0 u = 0 ∧ B u 0 = 0 := by
    constructor
    · simpa only [zero_smul,zero_mul] using hc 0 u u
    simpa only [zero_smul,zero_mul] using hd 0 u u
  suffices t : B w w = 0 ∧ ∀ v, B w v + B v w = 0 from t.1
  have hw : w ∈ Submodule.span R (Set.range (d K R)) := by rw [span]; trivial
  induction hw using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨a,rfl⟩ := hu
    refine ⟨he a,fun v => ?_⟩
    have hv : v ∈ Submodule.span R (Set.range (d K R)) := by rw [span]; trivial
    induction hv using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨b,rfl⟩ := hv
      have t := he (a+b)
      rwa [d_add,ha,hb,hb,he,he,zero_add,add_zero] at t
    | zero => rw [(hz _).1,(hz _).2,zero_add]
    | add _ _ _ _ h k => rw [hb,ha,add_add_add_comm,h,k,zero_add]
    | smul _ _ _ h => rw [hd,hc,←mul_add,h,mul_zero]
  | zero => exact ⟨(hz _).1,fun v => by rw [(hz _).1,(hz _).2,zero_add]⟩
  | add u v _ _ h k =>
    constructor
    · rw [ha,hb,hb,h.1,k.1,zero_add,add_zero,h.2]
    intro z
    rw [ha,hb,add_add_add_comm,h.2,k.2,zero_add]
  | smul r _ _ h =>
    constructor
    · rw [hc,hd,h.1,mul_zero,mul_zero]
    intro z
    rw [hc,hd,←mul_add,h.2,mul_zero]

theorem alternating [Fintype ι] (F : (ι → Ω K R) →ₘₗ[R] R)
    {J : (ι → R) → R} (h : Jacobian K J) (hf : ∀ a, F (d K R ∘ a) = J a)
    (x : ι → Ω K R) (i j : ι) (e : x i = x j) (hij : i ≠ j) : F x = 0 := by
  let B : Ω K R → Ω K R → R := fun u v => F (update (update x i u) j v)
  have hB (u v : Ω K R) : B u v = F (update (update x j v) i u) :=
    congrArg F (update_comm hij u v x)
  have ht : B (x i) (x i) = 0 := by
    apply diagonal
    · intro u v w
      rw [hB,hB,hB,F.map_update_add]
    · intro u v w
      exact F.map_update_add _ _ _ _
    · intro r u v
      rw [hB,hB,F.map_update_smul,smul_eq_mul,RingHom.id_apply]
    · intro r u v
      exact F.map_update_smul _ _ _ _
    intro a
    exact repeat_on_d F h hf hij a x
  unfold B at ht
  rwa [update_eq_self,e,update_eq_self] at ht

/-- Evaluation on exact differentials uses the very same argument order
as the release, so a determinant convention is not being chosen here. -/
def restrict (K ι R : Type) [Field K] [CommRing R] [Algebra K R] :
    AlternatingMap R (Ω K R) R ι →ₗ[R] poly K ι R where
  toFun F := ⟨fun x => F (d K R ∘ x),by
    change Jacobian K _
    constructor
    · intro x i a b
      rw [comp_update,comp_update,comp_update,d_add,F.map_update_add]
    · intro x i a b
      rw [comp_update,comp_update,comp_update,d_mul,F.map_update_add,
        F.map_update_smul,F.map_update_smul,smul_eq_mul,smul_eq_mul]
    · intro x i c
      rw [comp_update,d_base]
      exact F.toMultilinearMap.map_update_zero _ _
    intro x i j hij
    rw [comp_update]
    exact F.map_eq_zero_of_eq _ (by rw [update_self,update_of_ne (Ne.symm hij)]; rfl) hij⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_bijective (K ι R : Type) [Field K] [CommRing R] [Algebra K R] [Fintype ι] :
    Bijective (restrict K ι R) := by
  constructor
  · intro F G he
    apply AlternatingMap.ext
    have ht (a : ι → R) : (F-G).toMultilinearMap (d K R ∘ a) = 0 :=
      sub_eq_zero.mpr (congrArg (fun a' : poly K ι R => a'.val a) he)
    exact fun x => sub_eq_zero.mp (zero_on_d _ ht x)
  intro J
  obtain ⟨F,hf⟩ := multilinear (show Jacobian K J.val from J.property)
  let G : AlternatingMap R (Ω K R) R ι :=
    { toMultilinearMap := F, map_eq_zero_of_eq' := alternating F J.property hf }
  exact ⟨G,Subtype.ext (funext hf)⟩

#print axioms zero_on_d
#print axioms alternating
#print axioms restrict_bijective
end SpringerDifferentials
