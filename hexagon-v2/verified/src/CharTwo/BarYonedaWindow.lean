import CharTwo.BarYonedaSequence

/-!
# Comparing one exact sequence with an injective resolution

A comparison sends the middle module into one term. Its restriction on
the left and its coboundary on the right give the indicated end maps.
-/
namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [Ring A] [Algebra K A]
    [Module.Finite K A] (ε : A →ₐ[K] K) {X X' Y Y' : Obj A} {p : ℕ}

abbrev ToI (X : Obj A) := X.V →ₗ[A] I ε

def At (p : ℕ) (u : ToI ε X) : Prop := ∀ x, u x ∈ term ε p

structure Cocycle (p : ℕ) (u : ToI ε X) : Prop where
  atTerm : At ε p u
  closed : ∀ x, δ ε (u x) = 0

def Difference (p : ℕ) (u v : ToI ε X) : Prop :=
  ∃ t : ToI ε X, At ε p t ∧ ∀ x, δ ε (t x) = u x - v x

namespace Short
variable (s : Short X Y)

def Rep (p : ℕ) (u : ToI ε X) (v : ToI ε Y) : Prop :=
  ∃ f : ToI ε s.M, At ε p f ∧ (∀ x, f (s.i x) = u x) ∧
    ∀ m, δ ε (f m) = v (s.p m)

variable {ε s} {u u' : ToI ε X} {v v' : ToI ε Y}

theorem Rep.right (h : s.Rep ε p u v) : Cocycle ε (p+1) v := by
  obtain ⟨f,hf,_,he⟩ := h
  constructor
  · intro y
    obtain ⟨m,rfl⟩ := s.surj y
    rw [← he]
    exact δ_mem ε (hf m)
  · intro y
    obtain ⟨m,rfl⟩ := s.surj y
    rw [← he,δ_sq]

omit [CharP K 2] [Module.Finite K A] in
theorem extend (s : Short X Y) (hu : At ε p u) :
    ∃ f : ToI ε s.M, At ε p f ∧ ∀ x, f (s.i x) = u x := by
  obtain ⟨f,hf⟩ := term_injective ε p s.i s.inj (u.codRestrict _ hu)
  exact ⟨(term ε p).subtype.comp f,fun m => (f m).property,
    fun x => congrArg Subtype.val (LinearMap.congr_fun hf x)⟩

omit [CharP K 2] in
theorem represents (s : Short X Y) (hu : Cocycle ε p u) :
    ∃ v, s.Rep ε p u v := by
  obtain ⟨f,hf,hi⟩ := s.extend hu.atTerm
  obtain ⟨v,hv⟩ := s.descend ((δ ε).comp f)
    (fun x => by rw [LinearMap.comp_apply,hi,hu.closed])
  exact ⟨v,f,hf,hi,fun m => (hv m).symm⟩

omit [CharP K 2] in
theorem Rep.pre {t : Short X' Y'} {a : Hom X X'} {b : Hom Y Y'}
    {u : ToI ε X'} {v : ToI ε Y'} (h : t.Rep ε p u v) (k : s.Maps t a b) :
    s.Rep ε p (u.comp a) (v.comp b) := by
  obtain ⟨f,hf,hi,hp⟩ := h
  obtain ⟨g,gi,gp⟩ := k
  exact ⟨f.comp g,fun x => hf (g x),fun x => (congrArg f (gi x)).trans (hi _),
    fun x => (hp (g x)).trans (congrArg v (gp x))⟩

theorem Rep.post (h : s.Rep ε p u v) (T : chainMaps ε) {q : ℕ} (hq : Raises ε T.val q) :
    s.Rep ε (q+p) (T.val.comp u) (T.val.comp v) := by
  obtain ⟨f,hf,hi,hp⟩ := h
  refine ⟨T.val.comp f,?_,fun x => congrArg T.val (hi x),?_⟩
  · intro x
    rw [Nat.add_comm]
    exact hq p _ (hf x)
  · intro x
    exact ((chainMaps_iff ε _).mp T.property (f x)).trans (congrArg T.val (hp x))

omit [CharP K 2] in
theorem Rep.add (h : s.Rep ε p u v) (k : s.Rep ε p u' v') :
    s.Rep ε p (u+u') (v+v') := by
  obtain ⟨f,hf,hi,hp⟩ := h
  obtain ⟨g,hg,gi,gp⟩ := k
  exact ⟨f+g,fun x => (term ε p).add_mem (hf x) (hg x),
    fun x => congrArg₂ (·+·) (hi x) (gi x),
    fun x => (map_add _ _ _).trans (congrArg₂ (·+·) (hp x) (gp x))⟩

omit [CharP K 2] in
theorem Rep.adjust (h : s.Rep ε p u v) (hd : Difference ε p v v') : s.Rep ε p u v' := by
  obtain ⟨f,hf,hi,hp⟩ := h
  obtain ⟨t,ht,he⟩ := hd
  refine ⟨f-t.comp s.p,fun x => (term ε p).sub_mem (hf x) (ht _),?_,?_⟩
  · intro x
    rw [LinearMap.sub_apply,LinearMap.comp_apply,s.zero,map_zero,sub_zero,hi]
  · intro x
    rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hp,he,sub_sub_cancel]

theorem Rep.compare (h : s.Rep ε p u v) (k : s.Rep ε p u' v')
    (ha : u = u' ∨ ∃ q, p = q+1 ∧ Difference ε q u u') : Difference ε p v v' := by
  obtain ⟨f,hf,hi,hp⟩ := h
  obtain ⟨g,hg,gi,gp⟩ := k
  have aux : ∃ z : ToI ε s.M, At ε p z ∧ (∀ m, δ ε (z m) = 0) ∧
      ∀ x, z (s.i x) = u x - u' x := by
    rcases ha with rfl | ⟨q,rfl,t,ht,he⟩
    · exact ⟨0,fun _ => Submodule.zero_mem _,fun _ => map_zero _,fun x => (sub_self _).symm⟩
    obtain ⟨r,hr,hr'⟩ := s.extend ht
    exact ⟨(δ ε).comp r,fun x => δ_mem ε (hr x),fun x => δ_sq ε (r x),
      fun x => (congrArg (δ ε) (hr' x)).trans (he x)⟩
  obtain ⟨z,hz,hc,hz'⟩ := aux
  obtain ⟨w,hw⟩ := s.descend (f-g-z) (fun x => by
    rw [LinearMap.sub_apply,LinearMap.sub_apply,hi,gi,hz',sub_self])
  refine ⟨w,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := s.surj y
    rw [hw]
    exact (term ε p).sub_mem ((term ε p).sub_mem (hf x) (hg x)) (hz x)
  · intro y
    obtain ⟨x,rfl⟩ := s.surj y
    rw [hw,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub,hp,gp,hc,sub_zero]

end Short
end
end CharTwo.Bar.Yoneda
