import CharTwo.SymbolActions

/-!
# Compatibility of conjugation and the grading of the puncture

A section can be multiplied by a power of each coordinate square to obtain
a global function. The projection formula for homogeneous multipliers thus
reduces compatibility on an arbitrary section to the graded action on the
polynomial cohomology ring. This includes negative internal degrees.
-/

namespace CharTwo
open Symbol Vertex MvPolynomial
noncomputable section
set_option autoImplicit false

namespace Symbol
variable {K ι : Type} [Field K] [CharP K 2] [DecidableEq ι] [Fintype ι]
  {D : Differential K (Poly ι K)} (h : Quadratic D)

theorem section_proj_mul {p : ℤ} (q : ℤ) (x : Puncture D) {y : Puncture D}
    (hy : SectionHom D p y) :
    sectionProj h (q+p) (x*y) = sectionProj h q x * y := by
  obtain ⟨T,hT⟩ := sections_sum h x
  rw [← hT, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn := sectionPart_hom h n x
  by_cases he : q = n
  · subst n
    rw [(hn.mul hy).proj_self, hn.proj_self]
  · rw [(hn.mul hy).proj_other h (by omega), hn.proj_other h he, zero_mul]

omit [Fintype ι] in
theorem restricted_hom {x : D.H} {n : ℕ} (hx : x ∈ polyPiece D n) :
    SectionHom D (n : ℤ) (Vertex.restrict D x) := by
  obtain ⟨z,hz,rfl⟩ := D.mem_piece.mp hx
  exact SectionHom.global (hom_nat.mpr ((mem_homogeneousSubmodule _ _).mp hz))

include h in
omit [CharP K 2] [DecidableEq ι] [Fintype ι] in
@[elab_as_elim] theorem poly_piece_induction {P : D.H → Prop} (x : D.H) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (hom : ∀ n y, y ∈ polyPiece D n → P y) : P x := by
  obtain ⟨z, rfl⟩ := D.cls_surjective x
  rw [← h.sum_cls z]
  refine Finset.sum_induction _ P add zero (fun n _ => hom n _ ?_)
  exact D.mem_piece.mpr ⟨_, (mem_homogeneousSubmodule _ _).mpr
    (hom_nat.mp (component_hom _ _)), rfl⟩

include h in
omit [CharP K 2] [DecidableEq ι] [Fintype ι] in
theorem poly_additive_ext {S : Type} [AddCommGroup S] (f g : D.H →+ S)
    (hom : ∀ n x, x ∈ polyPiece D n → f x = g x) (x : D.H) : f x = g x := by
  induction x using poly_piece_induction h with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | hom n x hx => exact hom n x hx

variable (e : ↥(Puncture D) →ₐ[K] ↥(Puncture D))
  (he : ∀ {n : ℕ} {x : D.H}, x ∈ polyPiece D n →
    SectionHom D n (e (Vertex.restrict D x)))

include he in
theorem section_map_proj_res (q : ℤ) (a : D.H) :
    e (sectionProj h q (Vertex.restrict D a)) =
      sectionProj h q (e (Vertex.restrict D a)) := by
  let r := (Vertex.restrict D).toAddMonoidHom
  let u := e.toAddMonoidHom
  let p := sectionProj h q
  refine poly_additive_ext h (u.comp (p.comp r)) (p.comp (u.comp r)) ?_ a
  intro n x hx
  have h₁ := restricted_hom hx
  have h₂ := he hx
  by_cases hn : q = n
  · subst q
    exact (congrArg e (h₁.proj_self h)).trans (h₂.proj_self h).symm
  · exact (congrArg e (h₁.proj_other h hn)).trans
      ((map_zero e).trans (h₂.proj_other h hn).symm)

include he in
theorem section_map_proj (e' : ↥(Puncture D) →ₐ[K] ↥(Puncture D))
    (hinv : ∀ x, e (e' x) = x) (hinj : Function.Injective e) (q : ℤ) (x : Puncture D) :
    e (sectionProj h q x) =
      sectionProj h q (e x) := by
  let y := sectionProj h q (e x)
  suffices ht : sectionProj h q x = e' y by
    exact (congrArg e ht).trans (hinv y)
  apply Subtype.ext
  funext i
  obtain ⟨n, a, ha⟩ := SectionPull.clear (squareClass D) x i
  let d := Vertex.restrict D (squareClass D i ^ n)
  have hs : squareClass D i ∈ polyPiece D 2 :=
    D.mem_piece.mpr ⟨_, (mem_homogeneousSubmodule _ _).mpr ((isHomogeneous_X K i).pow 2), rfl⟩
  have hd : SectionHom D (n * (2 : ℤ)) d := by
    change SectionHom D _ (Vertex.restrict D (_ ^ n))
    rw [map_pow]
    exact (restricted_hom hs).pow n
  have hg : SectionHom D (n * (2 : ℤ)) (e d) := by
    change SectionHom D _ (e (Vertex.restrict D (_ ^ n)))
    rw [map_pow, map_pow]
    exact (he hs).pow n
  have hmul : sectionProj h q x * d = e' y * d := by
    apply hinj
    change x * d = Vertex.restrict D a at ha
    rw [map_mul e (e' y), hinv,
      ← section_proj_mul h q x hd, ha, section_map_proj_res h e he, ← ha, map_mul]
    exact section_proj_mul h q _ hg
  have hu : IsUnit (d.val i) := by
    change IsUnit (localize D {i} (_ ^ n))
    rw [map_pow]
    exact (Cover.unit_singleton _ _).pow n
  exact hu.mul_right_cancel (congrArg (fun z : Puncture D => z.val i) hmul)

end Symbol

namespace AffineGroup
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}

theorem actSections_proj (g : G.Point K) (q : ℤ) (x : Puncture G.polyD) :
    actSections g (sectionProj G.model.quadratic q x) =
      sectionProj G.model.quadratic q (actSections g x) := by
  refine section_map_proj G.model.quadratic (actSections g) ?_ (actSections g⁻¹)
    (actSections_inv g) (actSections_injective g) q x
  intro n a ha
  rw [actSections_res]
  exact restricted_hom (actPoly_graded g ha)

theorem actSections_graded (g : G.Point K) {q : ℤ} {x : Puncture G.polyD}
    (hx : SectionHom G.polyD q x) : SectionHom G.polyD q (actSections g x) := by
  have he := actSections_proj g q x
  rw [hx.proj_self] at he
  exact he.symm ▸ (show SectionHom G.polyD q
    (sectionProj G.model.quadratic q (actSections g x)) from sectionPart_hom _ _ _)

end AffineGroup
end
end CharTwo
