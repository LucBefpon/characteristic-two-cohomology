import CharTwo.BarAlternateTransport

/-!
# Canonical equivalence of the derived endomorphism algebras

For every comparison lifting the identity, a square commutes up to
homotopy exactly when the two sides represent corresponding classes.
For homogeneous representatives the homotopy can be homogeneous.
-/

namespace CharTwo.Bar.Alternate.Model
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {ε : A →ₐ[K] K}
    [CharP K 2] (R S T : Model ε)


def equiv : R.Ext ≃ₐ[K] S.Ext := (R.compare S).equivalence (S.compare R)

theorem equiv_eq (u : R.Comparison S) (v : S.Comparison R) :
    (R.equiv S).toAlgHom = u.transport v := (R.compare S).transport_eq _ u v

theorem equiv_apply (u : R.Comparison S) (v : S.Comparison R) (x : R.Ext) :
    R.equiv S x = u.transport v x := DFunLike.congr_fun (R.equiv_eq S u v) x

theorem equiv_cls (u : R.Comparison S) (v : S.Comparison R) (F : R.cycles) :
    R.equiv S (R.cls F) = S.cls (u.conjugate v F) := R.equiv_apply S u v _

theorem equiv_symm : (R.equiv S).symm = S.equiv R := rfl

theorem equiv_refl : R.equiv R = AlgEquiv.refl := by
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun (Comparison.transport_id (R.compare R) (R.compare R)) x

theorem equiv_trans : (R.equiv S).trans (S.equiv T) = R.equiv T := by
  apply AlgEquiv.ext
  intro x
  have h := (R.compare S).transport_comp (S.compare R) (S.compare T) (T.compare S)
  exact DFunLike.congr_fun (h.trans
    (R.equiv_eq T ((S.compare T).comp (R.compare S))
      ((S.compare R).comp (T.compare S))).symm) x

theorem equiv_mem_grade {q : ℕ} {x : R.Ext} :
    R.equiv S x ∈ S.grade q ↔ x ∈ R.grade q := by
  constructor
  · intro hx
    have h : (R.equiv S).symm (R.equiv S x) ∈ R.grade q :=
      (S.compare R).transport_mem_grade (R.compare S) hx
    rwa [AlgEquiv.symm_apply_apply] at h
  exact (R.compare S).transport_mem_grade (S.compare R)

theorem equiv_grade (q : ℕ) :
    (R.grade q).map (R.equiv S).toLinearMap = S.grade q := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (R.equiv_mem_grade S).mpr hx
  intro y hy
  obtain ⟨x,rfl⟩ := (R.equiv S).surjective y
  exact ⟨x,(R.equiv_mem_grade S).mp hy,rfl⟩

theorem equiv_iff (u : R.Comparison S) {F : R.cycles} {G : S.cycles} :
    R.equiv S (R.cls F) = S.cls G ↔ R.Homotopic S (u.map.comp F.val) (G.val.comp u.map) := by
  let v := S.compare R
  rw [R.equiv_cls S u v,S.cls_eq_iff]
  constructor
  · intro h
    exact (((u.retract v).post (u.chain.comp (R.closed F))).symm).trans (h.pre u.chain)
  intro h
  exact (h.pre v.chain).trans ((v.retract u).post (S.closed G))

theorem equiv_iff_graded (u : R.Comparison S) {F : R.cycles} {G : S.cycles}
    {q : ℕ} (hf : R.Raises R F.val q) (hg : S.Raises S G.val q) :
    R.equiv S (R.cls F) = S.cls G ↔
      R.GradedHomotopic S q (u.map.comp F.val) (G.val.comp u.map) := by
  have hu := u.degree.comp hf
  rw [zero_add] at hu
  exact (R.equiv_iff S u).trans ⟨fun h =>
    h.graded (u.chain.comp (R.closed F)) ((S.closed G).comp u.chain) hu (hg.comp u.degree),
    GradedHomotopic.forget⟩

theorem equiv_class_composition (u : R.Comparison S) (v : S.Comparison R) (F G : R.cycles) :
    R.equiv S (R.cls (F*G)) = S.cls ((u.conjugate v F) * (u.conjugate v G)) := by
  rw [map_mul,map_mul,R.equiv_cls S u v,R.equiv_cls S u v,map_mul]

end
end CharTwo.Bar.Alternate.Model
