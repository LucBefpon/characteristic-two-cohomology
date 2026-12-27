import CharTwo.BarYonedaComparison

/-!
# Pulling a term of the resolution back along a cocycle

Every cocycle is a map into the kernel of the next differential. The
fiber product of the previous resolution term with its domain realizes
the actual short exact sequence. The comparison diagram gives a morphism
into this sequence, including for arbitrary given endpoint maps.
-/
namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (ε : A →ₐ[K] K) {X X' Y Y' : Obj A} {p : ℕ}

structure Identifies (p : ℕ) (u : ToI ε X) : Prop extends Cocycle ε p u where
  inj : Function.Injective u
  exact : ∀ z ∈ term ε p, δ ε z = 0 → ∃ x, u x = z

def kernel (p : ℕ) : Submodule A (I ε) := term ε p ⊓ LinearMap.ker (δ ε)
def syzygy (p : ℕ) : Obj A := ⟨↥(kernel ε p)⟩
def inc (p : ℕ) : ToI ε (syzygy ε p) := (kernel ε p).subtype

theorem inc_identifies (p : ℕ) : Identifies ε p (inc ε p) :=
  ⟨⟨fun x => x.property.1,fun x => x.property.2⟩,Subtype.val_injective,
    fun z hz hd => ⟨⟨z,hz,hd⟩,rfl⟩⟩

variable {ε} {u : ToI ε X} {v : ToI ε Y}

theorem Identifies.factor {a : ToI ε X'} (h : Identifies ε p u) (k : Cocycle ε p a) :
    ∃ f : Hom X' X, u.comp f = a := by
  choose f hf using fun x => h.exact (a x) (k.atTerm x) (k.closed x)
  let g : Hom X' X := {
    toFun := f
    map_add' x y := h.inj (by rw [hf,map_add,map_add,hf,hf])
    map_smul' c x := h.inj (by rw [hf,map_smul,map_smul,hf];rfl) }
  exact ⟨g,LinearMap.ext hf⟩

def fiber (p : ℕ) (v : ToI ε Y) : Submodule A (I ε × Y.V) where
  carrier := {m | m.1 ∈ term ε p ∧ δ ε m.1 = v m.2}
  zero_mem' := ⟨Submodule.zero_mem _,(map_zero _).trans (map_zero _).symm⟩
  add_mem' {_x _y} hx hy := ⟨(term ε p).add_mem hx.1 hy.1,
    (map_add _ _ _).trans ((congrArg₂ (·+·) hx.2 hy.2).trans (map_add _ _ _).symm)⟩
  smul_mem' c _x hx := ⟨(term ε p).smul_mem c hx.1,
    (map_smul _ _ _).trans ((congrArg (c • ·) hx.2).trans (map_smul _ _ _).symm)⟩

variable [CharP K 2]

theorem previous {x : I ε} (h : x ∈ term ε (p+1)) (k : δ ε x = 0) :
    ∃ y ∈ term ε p, δ ε y = x := by
  have h' : (⟨x,h⟩ : term ε (p+1)) ∈ LinearMap.ker (differential ε (p+1)) :=
    LinearMap.mem_ker.mpr (Subtype.ext k)
  rw [← exact_next] at h'
  obtain ⟨y,hy⟩ := h'
  exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

def pullSequence (h : Identifies ε p u) (k : Cocycle ε (p+1) v) : Short X Y where
  M := ⟨↥(fiber p v)⟩
  i := (u.prod (0 : Hom X Y)).codRestrict (fiber p v) (fun x =>
    ⟨h.atTerm x,(h.closed x).trans (map_zero _).symm⟩)
  p := (LinearMap.snd A (I ε) Y.V).comp (fiber p v).subtype
  inj := fun _ _ he => h.inj (congrArg (fun m : ↥(fiber p v) => m.val.1) he)
  surj := fun y => by
    obtain ⟨x,hx,hd⟩ := previous (k.atTerm y) (k.closed y)
    exact ⟨⟨(x,y),hx,hd⟩,rfl⟩
  exact := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr rfl
    · intro m hm
      have hz : m.val.2 = 0 := LinearMap.mem_ker.mp hm
      obtain ⟨x,hx⟩ := h.exact _ m.property.1
        (m.property.2.trans ((congrArg v hz).trans (map_zero _)))
      exact ⟨x,Subtype.ext (Prod.ext hx hz.symm)⟩

theorem pull_rep (h : Identifies ε p u) (k : Cocycle ε (p+1) v) :
    (pullSequence h k).Rep ε p u v :=
  ⟨(LinearMap.fst A (I ε) Y.V).comp (fiber p v).subtype,fun m => m.property.1,
    fun _ => rfl,fun m => m.property.2⟩

theorem pull_maps (h : Identifies ε p u) (k : Cocycle ε (p+1) v) {s : Short X' Y'}
    (a : Hom X' X) (b : Hom Y' Y) (hs : s.Rep ε p (u.comp a) (v.comp b)) :
    s.Maps (pullSequence h k) a b := by
  obtain ⟨f,hf,hi,hp⟩ := hs
  refine ⟨(f.prod (b.comp s.p)).codRestrict (fiber p v) (fun x => ⟨hf x,hp x⟩),?_,fun _ => rfl⟩
  intro x
  exact Subtype.ext (Prod.ext (hi x) ((congrArg b (s.zero x)).trans (map_zero _)))

end
end CharTwo.Bar.Yoneda
