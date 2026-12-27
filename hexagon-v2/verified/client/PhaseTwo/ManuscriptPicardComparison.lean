import PhaseTwo.ManuscriptPicardContract

/-!
# Comparing the classes of two line bundles after descent

We use invertible submodules of the fraction field and record the common
character of a choice of generators after pullback. The character is
independent of the choice since a principal ideal has trivial character.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {R A M L : Type} [CommRing R] [CommRing A] [CommGroup M]
    [Field L] [Algebra R L] [IsFractionRing R L] {f : R →+* A}
    {I J U V : Submodule R L} {c d : M}

/-- The properties of the eigenspaces used in descent. -/
structure Grading (f : R →+* A) (M : Type) [CommGroup M] where
  eig : M → A → Prop
  zero : ∀ c, eig c 0
  add : ∀ {c a b}, eig c a → eig c b → eig c (a+b)
  mul : ∀ {c d a b}, eig c a → eig d b → eig (c*d) (a*b)
  image : ∀ a, eig 1 a ↔ ∃ b, f b = a
  injective : Function.Injective f
  unit : ∀ {c a}, eig c a → IsUnit a → c = 1

namespace Grading

variable (E : Grading f M)

def relates (f : R →+* A) (x : L) (a : A) : Prop :=
  ∃ b, algebraMap R L b = x ∧ f b = a

variable {x y : L} {a b : A}

omit [IsFractionRing R L] in
theorem relates.add (ha : relates f x a) (hb : relates f y b) : relates f (x+y) (a+b) := by
  obtain ⟨s,rfl,rfl⟩ := ha
  obtain ⟨t,rfl,rfl⟩ := hb
  exact ⟨s+t,map_add _ _ _,map_add _ _ _⟩

omit [IsFractionRing R L] in
theorem relates.mul (ha : relates f x a) (hb : relates f y b) : relates f (x*y) (a*b) := by
  obtain ⟨s,rfl,rfl⟩ := ha
  obtain ⟨t,rfl,rfl⟩ := hb
  exact ⟨s*t,map_mul _ _ _,map_mul _ _ _⟩

def Realizes (I J : Submodule R L) (c : M) : Prop :=
  ∃ (u : I → A) (v : J → A), (∀ i, E.eig c (u i)) ∧ (∀ j, E.eig c⁻¹ (v j)) ∧
    ∀ i j, relates f (i.val * j.val) (u i * v j)

variable {E}

omit [IsFractionRing R L] in
theorem paired (h : I*J = 1) (u : I → A) (v : J → A)
    (hu : ∀ i, E.eig c (u i)) (hv : ∀ j, E.eig c⁻¹ (v j))
    (he : ∀ i j, f (pair h i j) = u i * v j) : E.Realizes I J c :=
  ⟨u,v,hu,hv,fun i j => ⟨_,pair_map h i j,he i j⟩⟩

omit [IsFractionRing R L] in
theorem Realizes.inv (h : E.Realizes I J c) : E.Realizes J I c⁻¹ := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine ⟨v,u,hv,by rwa [inv_inv],fun i j => ?_⟩
  rw [mul_comm,mul_comm (v i)]
  exact he j i

omit [IsFractionRing R L] in
theorem Realizes.mul (h : E.Realizes I J c) (h' : E.Realizes U V d) :
    E.Realizes (I*U) (J*V) (c*d) := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  obtain ⟨p,q,hp,hq,hr⟩ := h'
  have right (t : J*V) : ∃ a, E.eig (c*d)⁻¹ a ∧ ∀ (i : I) (k : U),
      relates f (i.val*k.val*t.val) (u i*p k*a) := by
    obtain ⟨t,ht⟩ := t
    dsimp only
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro j hj l hl
      let j' : J := ⟨j,hj⟩
      let l' : V := ⟨l,hl⟩
      refine ⟨v j'*q l',by rw [mul_inv]; exact E.mul (hv j') (hq l'),fun i k => ?_⟩
      rw [mul_mul_mul_comm,mul_mul_mul_comm (u i)]
      exact (he i j').mul (hr k l')
    intro x y hx hy
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := hy
    refine ⟨a+b,E.add ha hb,fun i k => ?_⟩
    rw [mul_add,mul_add]
    exact (ha' i k).add (hb' i k)
  choose r er er' using right
  have left (s : I*U) : ∃ a, E.eig (c*d) a ∧ ∀ t : J*V,
      relates f (s.val*t.val) (a*r t) := by
    obtain ⟨s,hs⟩ := s
    dsimp only
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro i hi k hk
      exact ⟨_,E.mul (hu ⟨i,hi⟩) (hp ⟨k,hk⟩),fun t => er' t ⟨i,hi⟩ ⟨k,hk⟩⟩
    intro x y hx hy
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := hy
    refine ⟨a+b,E.add ha hb,fun t => ?_⟩
    rw [add_mul,add_mul]
    exact (ha' t).add (hb' t)
  choose s es es' using left
  exact ⟨s,r,es,er,es'⟩

theorem Realizes.trivial [Nontrivial R] (h : E.Realizes I J c) (he : I*J = 1)
    (hi : I.IsPrincipal) : c = 1 := by
  obtain ⟨u,v,hu,hv,hr⟩ := h
  obtain ⟨⟨x,hx⟩⟩ := hi
  have hn : x ≠ 0 := by
    rintro rfl
    obtain ⟨z,y,hz⟩ := pair_nonzero he (RingHom.id R)
    have hz' : z.val ∈ Submodule.span R {(0 : L)} := hx ▸ z.property
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hz'
    apply hz
    change pair he z y = 0
    apply IsFractionRing.injective R L
    rw [pair_map,← hr,smul_zero,zero_mul,map_zero]
  have hm : x ∈ I := by rw [hx]; exact Submodule.mem_span_singleton_self x
  have hj : x⁻¹ ∈ J := by
    refine mem_of_mul_mem ((mul_comm J I).trans he) _ (fun z => ?_)
    obtain ⟨z,hz⟩ := z
    dsimp only
    rw [hx,Submodule.mem_span_singleton] at hz
    obtain ⟨r,hr⟩ := hz
    rw [← hr,Algebra.smul_def,mul_left_comm,inv_mul_cancel₀ hn,mul_one]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  obtain ⟨b,hb,hb'⟩ := hr ⟨x,hm⟩ ⟨x⁻¹,hj⟩
  have hb₁ : b = 1 := IsFractionRing.injective R L
    (hb.trans ((mul_inv_cancel₀ hn).trans (map_one _).symm))
  rw [hb₁,map_one] at hb'
  exact E.unit (hu ⟨x,hm⟩) ⟨⟨_,_,hb'.symm,(mul_comm _ _).trans hb'.symm⟩,rfl⟩

theorem Realizes.principal [Nontrivial R] (h : E.Realizes I J 1) (he : I*J = 1) :
    I.IsPrincipal := by
  obtain ⟨u,v,hu,hv,hr⟩ := h
  rw [inv_one] at hv
  choose p hp using fun i => (E.image _).mp (hu i)
  choose q hq using fun j => (E.image _).mp (hv j)
  apply ManuscriptPicard.principal he (u := p) (v := q)
  intro i j
  obtain ⟨b,hb,hb'⟩ := hr i j
  have e : b = pair he i j := IsFractionRing.injective R L (hb.trans (pair_map he i j).symm)
  apply E.injective
  rw [← e,map_mul,hp,hq,hb']

end Grading
end PhaseTwo.ManuscriptPicard
