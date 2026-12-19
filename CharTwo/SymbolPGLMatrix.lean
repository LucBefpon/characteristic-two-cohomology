import CharTwo.SymbolPGLCover
import Mathlib.RingTheory.AdjoinRoot

/-!
# Projective matrix coordinates on arbitrary test algebras

An invertible matrix M determines the coordinates Mᵢ Mⱼ / det M on
the quotient. Adjoining a root of the inverse determinant permits a
determinant-one representative. No root in the input algebra is chosen.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup Polynomial
variable (K : Type) [Field K]
variable {R : Type} [CommRing R] [Algebra K R]

abbrev GL2 (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

abbrev M {R : Type} [CommRing R] (g : GL2 R) (i : I) := g.val i.1 i.2
abbrev detInv {R : Type} [CommRing R] (g : GL2 R) : R :=
  ((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ)

abbrev ratio {R : Type} [CommRing R] (g : GL2 R) (i j : I) := detInv g * (M g i * M g j)

theorem root_extension (r : R) :
    ∃ (W : Type) (_ : CommRing W) (_ : Algebra K W) (f : R →ₐ[K] W),
      Function.Injective f ∧ ∃ t : W, t^2 = f r := by
  let p : R[X] := X^2 - C r
  let i := AdjoinRoot.of p
  let : Algebra K (AdjoinRoot p) := (i.comp (algebraMap K R)).toAlgebra
  let f : R →ₐ[K] AdjoinRoot p := ⟨i,fun _ => rfl⟩
  refine ⟨AdjoinRoot p,inferInstance,inferInstance,f,?_,AdjoinRoot.root p,?_⟩
  · by_cases h : Nontrivial R
    · exact AdjoinRoot.of.injective_of_monic_of_degree_pos
        (monic_X_pow_sub_C _ (by decide : (2:ℕ) ≠ 0)) (by
          rw [degree_X_pow_sub_C (by decide : 0<2)];norm_num)
    exact fun x y _ => (not_nontrivial_iff_subsingleton.mp h).elim x y
  have he := AdjoinRoot.mk_self (f := p)
  change AdjoinRoot.mk p (X^2-C r) = 0 at he
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at he
  exact sub_eq_zero.mp he

omit [Algebra K R] in
theorem detInv_det (g : GL2 R) : detInv g * g.val.det = 1 :=
  (Matrix.GeneralLinearGroup.det g).inv_val

theorem matrix_point (g : GL2 R) :
    ∃ w : B K →ₐ[K] R, ∀ i j, w (q K i j) = ratio g i j := by
  obtain ⟨W,c,b,f,hf,t,ht⟩ := root_extension K (detInv g)
  have hd : (t * f (M g ia)) * (t * f (M g ie)) -
      (t * f (M g ib)) * (t * f (M g ic)) = 1 := by
    rw [mul_mul_mul_comm,mul_mul_mul_comm t (f (M g ib)),←mul_sub,←pow_two,ht,
      ←map_mul,←map_mul,←map_sub,←map_mul,show M g ia * M g ie - M g ib * M g ic =
        g.val.det from (Matrix.det_fin_two _).symm,detInv_det,map_one]
  let y := SL2.matrix (t*f (M g ia)) (t*f (M g ib)) (t*f (M g ic)) (t*f (M g ie)) hd
  let v := (SL2.evaluate K y).comp (incl K)
  have hx (i : I) : SL2.evaluate K y (x K i) = t*f (M g i) := by
    obtain ⟨i,j⟩ := i
    rw [x,SL2.eval_entry]
    fin_cases i <;> fin_cases j <;> rfl
  have hq (i j : I) : v (q K i j) = f (ratio g i j) := by
    rw [show v = (SL2.evaluate K y).comp (incl K) from rfl,AlgHom.comp_apply,incl_q,map_mul,hx,hx,
      mul_mul_mul_comm,←pow_two,ht,ratio,map_mul,map_mul]
  have hm (z : B K) : v z ∈ f.range := by
    induction z using q_induction K with
    | gen i j => exact ⟨ratio g i j,(hq i j).symm⟩
    | scalar r => rw [AlgHom.commutes];exact f.range.algebraMap_mem r
    | add a b ha hb => rw [map_add];exact f.range.add_mem ha hb
    | mul a b ha hb => rw [map_mul];exact f.range.mul_mem ha hb
  let e := AlgEquiv.ofInjective f hf
  let w := e.symm.toAlgHom.comp (v.codRestrict _ hm)
  refine ⟨w,fun i j => hf ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply ⟨_,hm (q K i j)⟩)).trans (hq i j)

variable [CharP K 2]

def projectivePoint (g : GL2 R) : (group K).Point R := ⟨(matrix_point K g).choose⟩
theorem projective_q (g : GL2 R) (i j : I) :
    (projectivePoint K g).eval (q K i j) = ratio g i j := (matrix_point K g).choose_spec i j

theorem projective_SL (z : (S K).Point R) :
    projectivePoint K (Matrix.SpecialLinearGroup.toGL (SL2.points K R z)) = (projection K).point z := by
  apply Point.ext
  apply hom_ext
  intro i j
  rw [projective_q,point_q,ratio]
  have hd : Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL (SL2.points K R z)) = 1 :=
    Units.ext (SL2.points K R z).prop
  rw [detInv,hd,inv_one,Units.val_one,one_mul]
  rfl

end
end CharTwo.PGL2
