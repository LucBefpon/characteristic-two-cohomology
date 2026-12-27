import AstraSprint.OrbitTransfer

/-!
# The equivariant face comparison

For a strict quotient with a specified face, the isomorphism from the
Cartan algebra on the face commutes with the graded projection on every
leading term. This identifies the action coefficientwise, just as in
the full height comparison of Theorem B.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {J : Finset F.P} {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C}

section Rows
variable [Infinite K]

structure Rows (d : F.Data) (J : Finset F.P) (Y : G.AlgebraAction C) where
  equiv : d.GrW Y ≃ₐ[K] cartanFace d J
  bottom : d.W Y.rep (-1) = ⊥
  height : ∀ m z, faceHeightPart d J m (equiv z) ↔ z ∈ (d.heightFiltration Y).grade m
  action : ∀ (m : ℤ) (x : C) (hx : x ∈ d.W Y.rep m) (g : G.Point K)
      (i : face d J) (y : G.Point K),
    (equiv (d.leading Y m (Y.act g x) (d.W_act Y hx g))).val.coeff i y =
      (equiv (d.leading Y m x hx)).val.coeff i (g⁻¹*y)

variable {u : d.UpperIso X} {v : d.HeightIso X}

theorem projected_term (h : RestrictionResult d X Y u v f) (he : PointEquivariant X Y f)
    (hJ : J ⊆ d.roots) (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J)
    (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) :
    grRes he (v.equiv.symm (faceIncl d J (faceProj d J hJ (v.equiv (d.leading X m x hx))))) =
      d.leading Y m (f x) (he.map_W hx) := by
  let c := v.equiv (d.leading X m x hx)
  let a := faceProj d J hJ c
  have hc : c ∈ d.cartanPiece d.height m := (v.height m _).mpr ⟨⟨x,hx⟩,rfl⟩
  have ha : faceIncl d J a ∈ d.cartanPiece d.height m :=
    (faceIncl_height d J m a).mpr (faceProj_height d J hJ m hc)
  have hg : v.equiv.symm (faceIncl d J a) ∈ (d.heightFiltration X).grade m := by
    rw [← v.height,AlgEquiv.apply_symm_apply]
    exact ha
  obtain ⟨w,hw⟩ := hg
  change grRes he (v.equiv.symm (faceIncl d J a)) = _
  rw [← hw,grRes_term]
  apply ((d.heightFiltration Y).term_eq_iff _ ⟨f x,he.map_W hx⟩).mpr
  change f w.val - f x ∈ d.W Y.rep (m-1)
  rw [← map_sub]
  apply (h.gr_proj m _ (Submodule.sub_mem _ w.property hx)).mpr
  intro i _ hi
  have hm : i.val ∈ face d J := (hf i).mp hi
  have hdiff : d.leading X m (w.val - x) (Submodule.sub_mem _ w.property hx) =
      (d.heightFiltration X).term m w - d.leading X m x hx :=
    map_sub ((d.heightFiltration X).term m) w ⟨x,hx⟩
  rw [hdiff,map_sub,hw,AlgEquiv.apply_symm_apply,Subalgebra.coe_sub,
    AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,faceIncl_coeff,dite_eq_left hm,faceProj_coeff]
  exact sub_self _

theorem rows_of_projection (h : RestrictionResult d X Y u v f) (he : PointEquivariant X Y f)
    (hJ : J ⊆ d.roots)
    (T : Transfer.Height K (d.heightFiltration Y) (faceHeightPart d J))
    (hp : ∀ (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m),
      T.equiv (faceProj d J hJ (v.equiv (d.leading X m x hx))) =
        d.leading Y m (f x) (he.map_W hx)) :
    ∃ r : Rows d J Y, ∀ (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m),
      r.equiv (d.leading Y m (f x) (he.map_W hx)) =
        faceProj d J hJ (v.equiv (d.leading X m x hx)) := by
  have hc (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m) :
      T.equiv.symm (d.leading Y m (f x) (he.map_W hx)) =
        faceProj d J hJ (v.equiv (d.leading X m x hx)) :=
    T.equiv.symm_apply_eq.mpr (hp m x hx).symm
  refine ⟨⟨T.equiv.symm,T.bottom,?_,?_⟩,hc⟩
  · intro m z
    rw [T.grade,AlgEquiv.apply_symm_apply]
  intro m z hz g i y
  have hm := hz
  rw [← h.strict_W] at hm
  obtain ⟨x,hx,hxz⟩ := hm
  change f x = z at hxz
  subst z
  have eq : d.leading Y m (Y.act g (f x)) (d.W_act Y hz g) =
      d.leading Y m (f (X.act g x)) (he.map_W (d.W_act X hx g)) := by
    unfold leading
    exact congrArg ((d.heightFiltration Y).term m) (Subtype.ext (he g x).symm)
  rw [eq,hc m _ (d.W_act X hx g),hc m x hx,faceProj_coeff,faceProj_coeff]
  exact v.action _ _ _ _ _ _

end Rows

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] [IsReduced C]

theorem rows (red : G.Reductive) (u : d.UpperIso X) (v : d.HeightIso X)
    (he : PointEquivariant X Y f) (h : HaboushPowerLift d X Y f)
    (hj : OppositionStable d J) (hf : ∀ i : d.Λ, i ∈ survivingWeights u f ↔ i.val ∈ face d J) :
    ∃ r : Rows d J Y, ∀ (m : ℤ) (x : B) (hx : x ∈ d.W X.rep m),
      r.equiv (d.leading Y m (f x) (he.map_W hx)) =
        faceProj d J (hj.1.trans fun _ h => (mem_simpleRoots.mp h).1)
          (v.equiv (d.leading X m x hx)) := by
  have hr := prop_restriction_general red u v he h
  have hJ : J ⊆ d.roots := hj.1.trans fun _ h => (mem_simpleRoots.mp h).1
  let T := restriction_face_transfer red u v he h hj hf
  apply rows_of_projection hr he hJ T
  intro m x hx
  exact projected_term hr he hJ hf m x hx

end
end PhaseTwo.Orbit
