import CharTwo.ExampleG2SL4Group

/-!
A presentation used to compare an abstract type-G₂ group with the explicit
Chevalley model in characteristic two. The six short directions are indexed
as Eᵢ₃, E₃ᵢ. Their nine mutual brackets have one dependency, the scalar matrix.
-/
namespace CharTwo.AstraSprint.SL4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open G2SL4

abbrev I := Fin 3
abbrev Index := I ⊕ I ⊕ {p : I × I // p ≠ (2, 2)}

theorem card_index : Fintype.card Index = 14 := by decide

variable {K L M : Type} [Field K] [CharP K 2] [AddCommGroup L] [Module K L]
  [AddCommGroup M] [Module K M]

/-- Relations in short root directions. The third diagonal is redundant. -/
structure Frame (R : RestrictedLie K L) where
  e : I → L
  f : I → L
  ee : ∀ i j, R.bracket (e i) (e j) = 0
  ff : ∀ i j, R.bracket (f i) (f j) = 0
  xe : ∀ i j k, R.bracket (R.bracket (e i) (f j)) (e k) =
    (if j = k then e i else 0) + (if i = j then e k else 0)
  xf : ∀ i j k, R.bracket (R.bracket (e i) (f j)) (f k) =
    (if i = k then f j else 0) + (if i = j then f k else 0)
  diag : R.bracket (e 2) (f 2) = R.bracket (e 0) (f 0) + R.bracket (e 1) (f 1)

namespace Frame
variable {R : RestrictedLie K L} {T : RestrictedLie K M} (A : Frame R) (B : Frame T)

def x (i j : I) := R.bracket (A.e i) (A.f j)

def column : Index → L
  | .inl i => A.e i
  | .inr (.inl i) => A.f i
  | .inr (.inr p) => A.x p.val.1 p.val.2

def Total : Prop :=
  ∀ S : Submodule K L, (∀ i, A.e i ∈ S) → (∀ i, A.f i ∈ S) →
    (∀ i j, A.x i j ∈ S) → S = ⊤

theorem span (ht : A.Total) : Submodule.span K (Set.range A.column) = ⊤ := by
  apply ht
  · intro i; exact Submodule.subset_span ⟨.inl i, rfl⟩
  · intro i; exact Submodule.subset_span ⟨.inr (.inl i), rfl⟩
  · intro i j
    by_cases hp : (i, j) = ((2, 2) : I × I)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [x, A.diag]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨.inr (.inr ⟨(0, 0), by decide⟩), rfl⟩)
        (Submodule.subset_span ⟨.inr (.inr ⟨(1, 1), by decide⟩), rfl⟩)
    · exact Submodule.subset_span ⟨.inr (.inr ⟨(i, j), hp⟩), rfl⟩

def basis (ht : A.Total) (hd : Module.finrank K L = 14) : Module.Basis Index K L :=
  Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank
    (A.span ht).ge (card_index.trans hd.symm)) (A.span ht).ge

theorem basis_apply (ht : A.Total) (hd : Module.finrank K L = 14) (i : Index) :
    A.basis ht hd i = A.column i :=
  Module.Basis.mk_apply _ _ _

def equiv (ha : A.Total) (hb : B.Total) (da : Module.finrank K L = 14)
    (db : Module.finrank K M = 14) : L ≃ₗ[K] M :=
  (A.basis ha da).equiv (B.basis hb db) (Equiv.refl _)

theorem equiv_apply (ha : A.Total) (hb : B.Total) (da : Module.finrank K L = 14)
    (db : Module.finrank K M = 14) (i : Index) :
    A.equiv B ha hb da db (A.column i) = B.column i := by
  rw [equiv, ← A.basis_apply ha da i, Module.Basis.equiv_apply, B.basis_apply]
  rfl

theorem ad_identity (x y z : L) :
    R.bracket (R.bracket x y) z = R.bracket x (R.bracket y z) + R.bracket y (R.bracket x z) := by
  have hj := R.jacobi x y z
  rw [R.bracket_comm z x, R.bracket_comm z] at hj
  exact ((module_add_eq_zero (K := K)).mp hj).symm

theorem map_bracket (ha : A.Total) (hb : B.Total) (da : Module.finrank K L = 14)
    (db : Module.finrank K M = 14) (u v : L) :
    A.equiv B ha hb da db (R.bracket u v) =
      T.bracket (A.equiv B ha hb da db u) (A.equiv B ha hb da db v) := by
  let g := A.equiv B ha hb da db
  have ge : ∀ i, g (A.e i) = B.e i := fun i => A.equiv_apply B ha hb da db (.inl i)
  have gf : ∀ i, g (A.f i) = B.f i :=
    fun i => A.equiv_apply B ha hb da db (.inr (.inl i))
  have gx0 : ∀ i j, (i,j) ≠ ((2,2) : I × I) → g (A.x i j) = B.x i j :=
    fun i j h => A.equiv_apply B ha hb da db (.inr (.inr ⟨(i, j), h⟩))
  have gx (i j : I) : g (A.x i j) = B.x i j := by
    by_cases h : (i, j) = ((2,2) : I × I)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [x, A.diag, x, B.diag, map_add]
      exact congrArg₂ (· + ·) (gx0 0 0 (by decide)) (gx0 1 1 (by decide))
    · exact gx0 i j h
  have ext (a : L) (h : ∀ i, g (R.bracket a (A.column i)) =
      T.bracket (g a) (g (A.column i))) :
      ∀ b, g (R.bracket a b) = T.bracket (g a) (g b) := by
    have he : g.toLinearMap.comp (R.bracket a) = (T.bracket (g a)).comp g.toLinearMap :=
      LinearMap.ext_on_range (A.span ha) h
    exact fun b => LinearMap.congr_fun he b
  have he (i : I) : ∀ b, g (R.bracket (A.e i) b) = T.bracket (g (A.e i)) (g b) := by
    apply ext
    rintro (j | j | ⟨⟨j,k⟩,_⟩)
    · rw [column, ge, ge, A.ee, B.ee, map_zero]
    · rw [column, ge, gf]
      exact gx i j
    · rw [column, gx, ge, R.bracket_comm, T.bracket_comm, x, x, A.xe, B.xe, map_add]
      split_ifs <;> simp only [ge, map_zero]
  have hf (i : I) : ∀ b, g (R.bracket (A.f i) b) = T.bracket (g (A.f i)) (g b) := by
    apply ext
    rintro (j | j | ⟨⟨j,k⟩,_⟩)
    · rw [column, ge, gf, R.bracket_comm, T.bracket_comm]
      exact gx j i
    · rw [column, gf, gf, A.ff, B.ff, map_zero]
    · rw [column, gx, gf, R.bracket_comm, T.bracket_comm, x, x, A.xf, B.xf, map_add]
      split_ifs <;> simp only [gf, map_zero]
  have hu : ∀ i, g (R.bracket v (A.column i)) = T.bracket (g v) (g (A.column i)) := by
    intro i
    rw [R.bracket_comm, T.bracket_comm]
    rcases i with i | i | ⟨⟨i,j⟩,_⟩
    · exact he i v
    · exact hf i v
    · change g (R.bracket (A.x i j) v) = T.bracket (g (A.x i j)) (g v)
      rw [gx, x, x, ad_identity, ad_identity, map_add, he, hf, hf, he, ge, gf]
  rw [R.bracket_comm, T.bracket_comm]
  exact ext v hu u

end Frame
end
end CharTwo.AstraSprint.SL4
