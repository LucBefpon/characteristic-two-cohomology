import CharTwo.BarYonedaSum

/-!
# The split extension and the zero class

These explicit representatives specify finite support in the graded
direct sum without reference to a cochain complex.
-/
namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {A : Type} [Ring A] (X : Obj A)

def split : Short X X where
  M := X.pair X
  i := LinearMap.inl A _ _
  p := X.snd X
  inj := fun _ _ h => congrArg Prod.fst h
  surj x := ⟨(0,x),rfl⟩
  exact := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr rfl
    · intro m hm
      exact ⟨m.1,Prod.ext rfl (LinearMap.mem_ker.mp hm).symm⟩

def splitSeq : (n : ℕ) → Seq X X n
  | 0 => .one (split X)
  | n+1 => .cons (split X) (splitSeq n)

variable {K : Type} [Field K] [Algebra K A] (ε : A →ₐ[K] K)

namespace Extension

def trivial : (n : ℕ) → Extension ε n
  | 0 => .zero 0
  | n+1 => .positive (splitSeq (unitObj ε) n)

def null (n : ℕ) : Classes ε n := (trivial ε n).project

variable [Module.Finite K A]

theorem split_rep {u : ToI ε X} {p : ℕ} (h : Cocycle ε p u) :
    (split X).Rep ε p u 0 :=
  ⟨u.comp (X.fst X),fun x => h.atTerm x.1,fun _ => rfl,fun x => h.closed x.1⟩

theorem splitSeq_rep (n : ℕ) {u : ToI ε X} {p : ℕ} (h : Cocycle ε p u) :
    (splitSeq X n).Rep ε p u 0 := by
  induction n generalizing p u with
  | zero => exact .one (split_rep X ε h)
  | succ n ih =>
    have hz : Cocycle ε (p+1) (0 : ToI ε X) :=
      ⟨fun _ => Submodule.zero_mem _,fun _ => map_zero _⟩
    exact .cons (split_rep X ε h) (ih hz)

variable [CharP K 2]

theorem trivial_checks (n : ℕ) : (trivial ε n).Checks 0 := by
  have hi : into ε 0 = 0 := map_zero (homEquiv ε)
  cases n with
  | zero =>
    change (unitMap ε).comp (0 : End ε) = into ε 0
    rw [hi,LinearMap.comp_zero]
  | succ n =>
    change (splitSeq (unitObj ε) n).Rep ε 0 (unitMap ε) (into ε 0)
    rw [hi]
    exact splitSeq_rep _ ε n (unit_identifies ε).toCocycle

theorem value_trivial (n : ℕ) : (trivial ε n).value = 0 :=
  (trivial_checks ε n).value_eq.trans (map_zero _)

theorem equiv_null (n : ℕ) : (equiv ε n (null ε n)).val = 0 := value_trivial ε n

theorem null_iff (n : ℕ) (x : Classes ε n) :
    x = null ε n ↔ (equiv ε n x).val = 0 := by
  rw [← equiv_null ε n]
  exact ⟨fun h => congrArg (fun z => (equiv ε n z).val) h,fun h => (equiv ε n).injective (Subtype.ext h)⟩

end Extension
end
end CharTwo.Bar.Yoneda
