import CharTwo.SymbolPairTranslation

/-!
# The canonical map on height-graded algebras

Use the original equivariant algebra map on the Rees quotient, even
when an inner adjustment was needed to compare the pairs. On the
Cartan side the corresponding square uses right translation.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction S} {Y : H.AlgebraAction R} {u : R ≃ₐ[K] S}

variable {i} [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    {F : G.Flag} {J : H.Flag} (t : H.Reductive) (b : F.Data) (d : J.Data)
    (h : i.Intertwines X.rep Y.rep u.toLinearEquiv)

namespace Intertwines

include t h in
theorem filtered : (d.heightFiltration Y).Preserves (b.heightFiltration X) u.toAlgHom :=
  fun m x => (h.height t b d m x).mpr

include t h in
theorem filtered_symm : (b.heightFiltration X).Preserves (d.heightFiltration Y) u.symm.toAlgHom :=
  fun m x hx => (h.height t b d m (u.symm x)).mp (by
    change u (u.symm x) ∈ _
    rw [u.apply_symm_apply]
    exact hx)

def heightGraded : d.GrW Y ≃ₐ[K] b.GrW X :=
  Increasing.grEquiv (h.filtered t b d) (h.filtered_symm t b d)

theorem grade (m : ℤ) (z : d.GrW Y) :
    h.heightGraded t b d z ∈ (b.heightFiltration X).grade m ↔ z ∈ (d.heightFiltration Y).grade m :=
  Increasing.grEquiv_grade _ _ m z

theorem leading (m : ℤ) (x : R) (hx : x ∈ d.W Y.rep m) :
    h.heightGraded t b d (d.leading Y m x hx) =
      b.leading X m (u x) ((h.height t b d m x).mpr hx) :=
  (h.filtered t b d).grMap_term m ⟨x,hx⟩

theorem induced {U : Submodule K R} {V : Submodule K S}
    (he : ∀ x, u x ∈ V ↔ x ∈ U) (z : d.GrW Y) :
    b.inducedPiece X V (h.heightGraded t b d z) ↔ d.inducedPiece Y U z := by
  have hc (m : ℤ) : h.heightGraded t b d ((d.heightFiltration Y).component m z) =
      (b.heightFiltration X).component m (h.heightGraded t b d z) :=
    (h.filtered t b d).grMap_component m z
  constructor
  · intro hz m
    obtain ⟨y,hy,hm,hs⟩ := hz m
    obtain ⟨x,rfl⟩ := u.surjective y
    refine ⟨x,(h.height t b d m x).mp hy,(he x).mp hm,(h.heightGraded t b d).injective ?_⟩
    rw [hc,h.leading]
    exact hs
  intro hz m
  obtain ⟨x,hx,hm,hs⟩ := hz m
  refine ⟨u x,(h.height t b d m x).mpr hx,(he x).mpr hm,?_⟩
  have heq := congrArg (h.heightGraded t b d) hs
  rw [h.leading,hc] at heq
  exact heq

end Intertwines

namespace Alignment

variable [Algebra.FiniteType K A] (s : G.Reductive) {g : H.Point K}
  (c : (i.thenIso (inner g)).Alignment F J) (r : d.HeightIso Y)

/-- A compatible comparison for the new pair, built from any comparison
for the original pair. -/
def rightHeight : b.HeightIso X := c.heightIso b d s t (h.adjust_alg g) r

theorem rightHeight_compat {D : H.AlgebraAction d.Cartan} (hd : d.Translates D) (z : d.GrW Y) :
    (c.rightHeight t b d h s r).equiv (h.heightGraded t b d z) =
      c.rightCartan b d s t D (r.equiv z) := by
  induction z using (d.heightFiltration Y).induction with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | hom m x =>
    have hx : x.val ∈ d.W Y.rep m := x.property
    let z := d.leading Y m (Y.act g⁻¹ x.val) (d.W_act Y hx _)
    have e : h.heightGraded t b d ((d.heightFiltration Y).term m x) =
        c.graded (h.adjust_alg g) b d z := by
      refine (h.leading t b d m x.val hx).trans (Eq.trans ?_
        (c.graded_leading (h.adjust_alg g) b d m _ (d.W_act Y hx g⁻¹)).symm)
      apply congrArg ((b.heightFiltration X).term m)
      apply Subtype.ext
      change u x.val = u (Y.act g (Y.act g⁻¹ x.val))
      rw [act_comp,mul_inv_cancel,Y.act_one,AlgHom.id_apply]
    rw [e,rightHeight,c.heightIso_compat]
    apply (c.cartan b d s t).injective.eq_iff.mpr
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro l
    funext y
    exact (r.action m x.val hx g⁻¹ l y).trans (hd _ _ l y).symm

theorem rightHeight_internal {D : H.AlgebraAction d.Cartan} (hd : d.Translates D)
    {U : Submodule K R} {V : Submodule K S} (he : ∀ x, u x ∈ V ↔ x ∈ U) (q : ℤ)
    (hr : ∀ z, r.equiv z ∈ d.cartanPiece d.degree q ↔ d.inducedPiece Y U z) (x : b.GrW X) :
    (c.rightHeight t b d h s r).equiv x ∈ b.cartanPiece b.degree q ↔ b.inducedPiece X V x := by
  obtain ⟨z,rfl⟩ := (h.heightGraded t b d).surjective x
  rw [c.rightHeight_compat t b d h s r hd,
    c.rightCartan_piece b d s t D hd _ _ (c.degree b d t),hr,h.induced t b d he]

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
