import PhaseTwo.RepDEtaleEqual

/-!
# Simultaneous lifts of two points through a central isogeny
-/
namespace PhaseTwo.CoverCommutator
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 440000

variable {K A B R S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}

/-- Every coefficient map preserves faithful flatness of the other side
of a pushout. No finite presentation of the algebras is required. -/
theorem square {i : A →ₐ[K] B} (hi : FaithfullyFlat i.toRingHom) (p : A →ₐ[K] R) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra K U) (u : R →ₐ[K] U) (v : B →ₐ[K] U),
      FaithfullyFlat u.toRingHom ∧ u.comp p = v.comp i := by
  let := i.toAlgebra
  let := p.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq fun k => (p.commutes k).symm
  have hf : Faithful R (R ⊗[A] B) := Clauses.faithfulBaseChange R hi
  have he : FaithfullyFlat (algebraMap R (R ⊗[A] B)) := faithfullyFlat_algebraMap.mpr hf
  exact ⟨R ⊗[A] B,inferInstance,inferInstance,_,_,he,(cartesian_of_tensor i p).square⟩

theorem extend_injective (G : AffineGroup K A) {i : R →ₐ[K] S}
    (hi : FaithfullyFlat i.toRingHom) : Function.Injective (Point.extend (G := G) i) := by
  let := i.toAlgebra
  have hh : Faithful R S := hi
  intro x y h
  exact Point.ext (AlgHom.ext fun a => Pure.injective hh.pure (congrArg (fun z => z.eval a) h))

theorem extend_point (π : Y.Hom G) (e : R →ₐ[K] S) (x : Y.Point R) :
    π.point (Point.extend e x) = Point.extend e (π.point x) := rfl

theorem extend_comp (x : G.Point R) (e : R →ₐ[K] S) (d : S →ₐ[K] T) :
    Point.extend d (Point.extend e x) = Point.extend (d.comp e) x := rfl

theorem one_lift (hπ : CentralIsogeny π) (x : G.Point R) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra K U) (i : R →ₐ[K] U) (a : Y.Point U),
      FaithfullyFlat i.toRingHom ∧ π.point a = Point.extend i x := by
  obtain ⟨U,_,_,i,v,hi,h⟩ := square hπ.faithful x.eval
  exact ⟨U,inferInstance,inferInstance,i,⟨v⟩,hi,Point.ext h.symm⟩

theorem pair_lift (hπ : CentralIsogeny π) (x y : G.Point R) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra K U)
      (i : R →ₐ[K] U) (a b : Y.Point U),
      FaithfullyFlat i.toRingHom ∧ π.point a = Point.extend i x ∧ π.point b = Point.extend i y := by
  obtain ⟨T,_,_,i,a,hi,ha⟩ := one_lift hπ x
  obtain ⟨U,_,_,j,b,hj,hb⟩ := one_lift hπ (Point.extend i y)
  refine ⟨U,inferInstance,inferInstance,j.comp i,Point.extend j a,b,
    Rep.faithful_comp _ _ hi hj,?_,hb⟩
  rw [extend_point,ha,extend_comp]

end
end PhaseTwo.CoverCommutator
