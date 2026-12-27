import RatFixed

/-!
# The elementary cochain complex used for derived fixed vectors

The inputs here are honest sequences of vector spaces and differentials.
No property of the release's total endomorphism objects is assumed.
-/

noncomputable section
namespace CharTwo.RatCoh
set_option autoImplicit false

structure Cpx (K : Type) [Field K] where
  V : ℕ → Type
  [group : ∀ n, AddCommGroup (V n)]
  [scalar : ∀ n, Module K (V n)]
  d : ∀ n, V n →ₗ[K] V (n+1)
  sq : ∀ n x, d (n+1) (d n x) = 0

attribute [instance] Cpx.group Cpx.scalar

namespace Cpx
variable {K : Type} [Field K] (C : Cpx K)

abbrev Z (n : ℕ) := LinearMap.ker (C.d n)

theorem closed {n : ℕ} (z : C.Z n) : C.d n z.val = 0 := LinearMap.mem_ker.mp z.property

def cob (n : ℕ) : C.V n →ₗ[K] C.Z (n+1) :=
  (C.d n).codRestrict _ fun x => LinearMap.mem_ker.mpr (C.sq n x)

def B : (n : ℕ) → Submodule K (C.Z n)
  | 0 => ⊥
  | n+1 => LinearMap.range (C.cob n)

abbrev H (n : ℕ) := ↥(C.Z n) ⧸ C.B n

def cls (n : ℕ) : C.Z n →ₗ[K] C.H n := (C.B n).mkQ

theorem onto (n : ℕ) : Function.Surjective (C.cls n) := (C.B n).mkQ_surjective

theorem cls_zero {n : ℕ} (x : C.Z n) : C.cls n x = 0 ↔ x ∈ C.B n :=
  Submodule.Quotient.mk_eq_zero _

theorem cls_eq {n : ℕ} (x y : C.Z n) : C.cls n x = C.cls n y ↔ x - y ∈ C.B n :=
  Submodule.Quotient.eq _

theorem cls_zero₀ (x : C.Z 0) : C.cls 0 x = 0 ↔ x = 0 := by
  rw [C.cls_zero, B, Submodule.mem_bot]

theorem cls_zero_succ (n : ℕ) (x : C.Z (n+1)) :
    C.cls (n+1) x = 0 ↔ ∃ y, C.d n y = x.val := by
  rw [C.cls_zero, B]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩

@[simp] theorem cls_cob (n : ℕ) (x : C.V n) : C.cls _ (C.cob n x) = 0 :=
  (C.cls_zero_succ n _).mpr ⟨x, rfl⟩

theorem cls_eq_succ (n : ℕ) (x y : C.Z (n+1)) :
    C.cls (n+1) x = C.cls (n+1) y ↔ ∃ z, C.d n z = x.val - y.val := by
  rw [← sub_eq_zero, ← map_sub, C.cls_zero_succ]
  rfl

structure Map (C D : Cpx K) where
  f : ∀ n, C.V n →ₗ[K] D.V n
  comm : ∀ n x, D.d n (f n x) = f (n+1) (C.d n x)

namespace Map
variable {C} {D E : Cpx K} (u : Map C D) (v : Map D E)

def onZ (n : ℕ) : C.Z n →ₗ[K] D.Z n :=
  ((u.f n).comp (C.Z n).subtype).codRestrict _ fun x =>
    LinearMap.mem_ker.mpr ((u.comm n x.val).trans (by rw [C.closed x, map_zero]))

@[simp] theorem onZ_val {n : ℕ} (x : C.Z n) : (u.onZ n x).val = u.f n x.val := rfl

theorem onZ_cob (n : ℕ) (x : C.V n) :
    u.onZ (n+1) (C.cob n x) = D.cob n (u.f n x) := Subtype.ext (u.comm n x).symm

def onH (n : ℕ) : C.H n →ₗ[K] D.H n :=
  (C.B n).mapQ (D.B n) (u.onZ n) (by
    cases n with
    | zero => rw [B]; exact bot_le
    | succ n =>
      rintro _ ⟨x, rfl⟩
      exact ⟨u.f n x, (u.onZ_cob n _).symm⟩)

theorem onH_cls {n : ℕ} (x : C.Z n) :
    u.onH n (C.cls n x) = D.cls n (u.onZ n x) := rfl

theorem onH_id (h : Map C C) (e : ∀ n x, h.f n x = x) (n : ℕ) :
    h.onH n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.onto n x
  exact congrArg (C.cls n) (show h.onZ n z = z from Subtype.ext (e n _))

theorem onH_comp (w : Map C E) (e : ∀ n x, w.f n x = v.f n (u.f n x)) (n : ℕ) :
    w.onH n = (v.onH n).comp (u.onH n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.onto n x
  exact congrArg (E.cls n) (show w.onZ n z = v.onZ n (u.onZ n z) from Subtype.ext (e n _))

theorem onH_add (v w : Map C D) (e : ∀ n x, w.f n x = u.f n x + v.f n x) (n : ℕ) :
    w.onH n = u.onH n + v.onH n := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := C.onto n x
  rw [LinearMap.add_apply, onH_cls, onH_cls, onH_cls, ← map_add]
  exact congrArg (D.cls n) (Subtype.ext (e n _))

end Map

structure SES (C D E : Cpx K) where
  i : Map C D
  p : Map D E
  mono : ∀ n, Function.Injective (i.f n)
  ker : ∀ n y, p.f n y = 0 ↔ ∃ x, i.f n x = y
  epi : ∀ n, Function.Surjective (p.f n)

end Cpx
end CharTwo.RatCoh
