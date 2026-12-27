import CharTwo.SymbolPairIntrinsicGrade

/-!
# The comparison squares for Tate cohomology and actual self-Ext

The transporter appears in the comparison of individual weight spaces.
The whole algebra has an intrinsic height filtration, and on that side
of the height comparison square we use the original pullback.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (s : G.Reductive) (t : H.Reductive)

theorem extU_adjust (g : H.Point K) (x : Untwist K H.FirstExt) :
    (i.thenIso (inner g)).extU x = i.extU ((H.extUntwist t.smooth).act g x) := by
  unfold AffineGroup.extUntwist
  rw [AlgebraAction.untwist_act,H.ext_action_field]
  change Untwist.of K G.FirstExt (((conjugate g).comp i.hom).pullExt x.val) =
    Untwist.of K G.FirstExt (i.hom.pullExt ((conjugate g).pullExt x.val))
  rw [Hom.pullExt_comp]
  rfl

omit [Algebra.FiniteType K A] in
theorem tateU_adjust (g : H.Point K) (x : Untwist K H.T) :
    (i.thenIso (inner g)).tateU x = i.tateU ((H.tateUntwist t.smooth).act g x) := by
  unfold AffineGroup.tateUntwist
  rw [AlgebraAction.untwist_act,H.tate_act]
  change Untwist.of K G.T (((conjugate g).comp i.hom).pullT x.val) =
    Untwist.of K G.T (i.hom.pullT ((conjugate g).pullT x.val))
  rw [Hom.pullT_comp]
  rfl

namespace Alignment

variable {i} {F : G.Flag} {J : H.Flag} {g : H.Point K} (c : (i.thenIso (inner g)).Alignment F J)
    (b : F.Data) (d : J.Data)

theorem ext_weight_translate (q : ℕ) (a : J.P) (x : Untwist K H.FirstExt) :
    i.extU ((H.extUntwist t.smooth).act g x) ∈ b.extWeightSpace s q (c.e a) ↔
      x ∈ d.extWeightSpace t q a := by
  rw [← i.extU_adjust t,c.ext_weight s t b d]

theorem tate_weight_translate (a : J.P) (x : Untwist K H.T) :
    i.tateU ((H.tateUntwist t.smooth).act g x) ∈
      b.schemeWeight (G.tateUntwist s.smooth).rep (c.e a) ↔
      x ∈ d.schemeWeight (H.tateUntwist t.smooth).rep a := by
  rw [← i.tateU_adjust t]
  exact c.scheme_weight b d ((i.thenIso (inner g)).tate_intertwines s t) a x

theorem tate_square :
    ∃ (D : H.AlgebraAction d.Cartan) (r : d.HeightIso (H.tateUntwist t.smooth))
      (v : b.HeightIso (G.tateUntwist s.smooth)), d.Translates D ∧
      ∀ z, v.equiv ((i.tate_intertwines s t).heightGraded t b d z) =
        c.rightCartan b d s t D (r.equiv z) := by
  obtain ⟨r,_,D,_,hd,_⟩ := (d.weights_and_degrees t).tate.height
  exact ⟨D,r,c.rightHeight t b d (i.tate_intertwines s t) s r,hd,
    c.rightHeight_compat t b d (i.tate_intertwines s t) s r hd⟩

theorem ext_square :
    ∃ (D : H.AlgebraAction d.Cartan) (r : d.HeightIso (H.extUntwist t.smooth))
      (v : b.HeightIso (G.extUntwist s.smooth)), d.Translates D ∧
      (∀ z, v.equiv ((i.ext_intertwines s t).heightGraded t b d z) =
        c.rightCartan b d s t D (r.equiv z)) ∧
      (∀ (q : ℕ) z, r.equiv z ∈ d.cartanPiece d.degree q ↔
        d.inducedPiece (H.extUntwist t.smooth) (Untwist.sub (H.FirstExtq q)) z) ∧
      (∀ (q : ℕ) z, v.equiv z ∈ b.cartanPiece b.degree q ↔
        b.inducedPiece (G.extUntwist s.smooth) (Untwist.sub (G.FirstExtq q)) z) := by
  obtain ⟨r,_,D,_,hd,_,_,hr⟩ := d.ext_graded t
  exact ⟨D,r,c.rightHeight t b d (i.ext_intertwines s t) s r,hd,
    c.rightHeight_compat t b d (i.ext_intertwines s t) s r hd,hr,
    fun q => c.rightHeight_internal t b d (i.ext_intertwines s t) s r hd
      (i.extU_degree q) q (hr q)⟩

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
