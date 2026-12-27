import PhaseTwo.CoverRange

/-!
# Regular functions with a chosen coefficient map

For an affine parameter space over E and an embedding i into the
coefficient ring R, take all finite R-linear combinations of regular
E-valued functions composed with i. We leave i explicit so that the
group we are lifting can use a different scalar action on R.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

def evaluations (v : Ω → A →ₐ[E] E) (i : E →+* R) : A → Ω → R :=
  fun a x => i (v x a)

def forms (v : Ω → A →ₐ[E] E) (i : E →+* R) : Submodule R (Ω → R) :=
  Submodule.span R (Set.range (evaluations v i))

theorem eval_mem (v : Ω → A →ₐ[E] E) (i : E →+* R) (a : A) :
    evaluations v i a ∈ forms v i :=
  Submodule.subset_span ⟨a,rfl⟩

theorem one_form (v : Ω → A →ₐ[E] E) (i : E →+* R) : (1 : Ω → R) ∈ forms v i := by
  have he : evaluations v i 1 = 1 := funext fun x => (congrArg i (map_one (v x))).trans (map_one i)
  rw [← he]
  exact eval_mem _ _ _

theorem form_mul {f g : Ω → R} (hf : f ∈ forms v i) (hg : g ∈ forms v i) :
    f * g ∈ forms v i := by
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨x,rfl⟩ := ha
    induction hg using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem b hb =>
      obtain ⟨y,rfl⟩ := hb
      have he : evaluations v i x * evaluations v i y = evaluations v i (x*y) := by
        funext t
        simp only [Pi.mul_apply,evaluations,map_mul]
      rw [he]
      exact eval_mem _ _ _

def values (v : Ω → A →ₐ[E] E) (i : E →+* R) : Subalgebra R (Ω → R) where
  carrier := forms v i
  zero_mem' := Submodule.zero_mem _
  one_mem' := one_form _ _
  add_mem' := Submodule.add_mem _
  mul_mem' := form_mul
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_form _ _)

theorem values_mem (f : Ω → R) : f ∈ values v i ↔ f ∈ forms v i := Iff.rfl

theorem value (v : Ω → A →ₐ[E] E) (i : E →+* R) (a : A) :
    (fun x => i (v x a)) ∈ values v i := eval_mem v i a

theorem constant (v : Ω → A →ₐ[E] E) (i : E →+* R) (r : R) :
    (fun _ => r) ∈ values v i := (values v i).algebraMap_mem r

theorem across {f : Ω → R} (hf : f ∈ values v i) (u : R → S)
    (hu : ∀ r s, u (r+s) = u r + u s) (hz : u 0 = 0)
    (hc : ∀ (r : R) (c : E), u (r * i c) = u r * j c) :
    (fun x => u (f x)) ∈ values v j := by
  suffices ∀ r : R, (fun x => u (r * f x)) ∈ values v j by simpa only [one_mul] using this 1
  change f ∈ forms v i at hf
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    intro r
    simp only [evaluations,hc]
    exact Subalgebra.mul_mem _ (constant _ _ _) (value _ _ _)
  | zero =>
    intro r
    simp only [Pi.zero_apply,mul_zero,hz]
    exact constant _ _ _
  | add a b _ _ ha hb =>
    intro r
    simp only [Pi.add_apply,mul_add,hu]
    exact Subalgebra.add_mem _ (ha r) (hb r)
  | smul c a _ ha =>
    intro r
    simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using ha (r*c)

theorem of_scalar {f : Ω → E} (hf : f ∈ values v (RingHom.id E)) :
    ∃ a : A, ∀ x, v x a = f x := by
  change f ∈ forms v (RingHom.id E) at hf
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    exact ⟨b,fun _ => rfl⟩
  | zero => exact ⟨0,fun x => map_zero (v x)⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,hr⟩ := ha
    obtain ⟨s,hs⟩ := hb
    exact ⟨r+s,fun x => by rw [map_add,hr,hs,Pi.add_apply]⟩
  | smul c a _ ha =>
    obtain ⟨r,hr⟩ := ha
    exact ⟨c • r,fun x => by rw [map_smul,hr,Pi.smul_apply]⟩

end
end PhaseTwo.RegularLift
