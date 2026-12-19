import CharTwo.VertexExtComplex
import CharTwo.VertexDirectProjection

/-!
# Ordinary Ext along the quotient of a finite free algebra

For an algebra T over the ambient polynomial ring P use Hom over P
into the ordinary injective resolution of P. Precomposition gives
the action of T. A family of relations cuts out the subcomplex of
maps factoring through the corresponding quotient of T.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}

abbrev Hom (K P T : Type) [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    (n : ℕ) := T →ₗ[P] I K P n

def mul (P : Type) [CommRing P] [Algebra P T] (t : T) : T →ₗ[P] T where
  toFun x := t*x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def act (t : T) (f : Hom K P T n) : Hom K P T n := f.comp (mul P t)

theorem act_apply (t : T) (f : Hom K P T n) (x : T) : act t f x = f (t*x) := rfl

theorem act_one (f : Hom K P T n) : act 1 f = f :=
  LinearMap.ext fun x => by rw [act_apply,one_mul]

theorem act_add (t u : T) (f : Hom K P T n) : act (t+u) f = act t f + act u f :=
  LinearMap.ext fun x => by rw [LinearMap.add_apply,act_apply,act_apply,act_apply,add_mul,map_add]

theorem act_sub (t u : T) (f : Hom K P T n) : act (t-u) f = act t f - act u f :=
  LinearMap.ext fun x => by rw [LinearMap.sub_apply,act_apply,act_apply,act_apply,sub_mul,map_sub]

theorem act_mul (t u : T) (f : Hom K P T n) : act t (act u f) = act (t*u) f :=
  LinearMap.ext fun x => by rw [act_apply,act_apply,act_apply,mul_left_comm,mul_assoc]

theorem act_diff (t : T) (f : Hom K P T n) :
    act t (homD K P T n f) = homD K P T n (act t f) := rfl

theorem act_sub_right (t : T) (f g : Hom K P T n) : act t (f-g) = act t f - act t g := rfl

theorem act_zero (t : T) : act t (0 : Hom K P T n) = 0 := rfl

def ideal (q : ι → T) (S : Finset ι) := Ideal.span (q '' (S : Set ι))

theorem ideal_empty : ideal q ∅ = ⊥ := by simp [ideal]

theorem ideal_insert [DecidableEq ι] {x : T} :
    x ∈ ideal q (insert i S) ↔ ∃ t, x - q i*t ∈ ideal q S := by
  rw [ideal,ideal,Finset.coe_insert,Set.image_insert_eq,Ideal.mem_span_insert]
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    exact ⟨a,by rw [mul_comm a,add_sub_cancel_left];exact hb⟩
  rintro ⟨a,ha⟩
  exact ⟨a,_,ha,by rw [mul_comm a,add_sub_cancel]⟩

def Regular (q : ι → T) : Prop :=
  ∀ (S : Finset ι) (i : ι), i ∉ S → ∀ t, q i*t ∈ ideal q S → t ∈ ideal q S

def Kills (q : ι → T) (S : Finset ι) (f : Hom K P T n) : Prop :=
  ∀ i ∈ S, act (q i) f = 0

theorem Kills.ideal_zero {f : Hom K P T n} (h : Kills q S f) {x : T} (hx : x ∈ ideal q S) :
    act x f = 0 := by
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,hi,rfl⟩ := ht
    exact h i hi
  | zero => exact LinearMap.ext fun y => by rw [act_apply,zero_mul,map_zero];rfl
  | add t u _ _ ht hu => rw [act_add,ht,hu,add_zero]
  | smul a t _ ht => rw [smul_eq_mul,←act_mul,ht,act_zero]

theorem kills_iff {f : Hom K P T n} : Kills q S f ↔ ∀ x ∈ ideal q S, f x = 0 := by
  refine ⟨fun h x hx => ?_,fun h j hj => LinearMap.ext fun t => ?_⟩
  · simpa only [act_apply,mul_one,LinearMap.zero_apply] using
      LinearMap.congr_fun (h.ideal_zero hx) 1
  rw [act_apply]
  exact h _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j,hj,rfl⟩))

end
end CharTwo.Canonical.Ambient
