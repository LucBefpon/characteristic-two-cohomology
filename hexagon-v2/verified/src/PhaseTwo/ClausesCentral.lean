import CharTwo.CentralIsogeny
import CharTwo.VertexOrbitOpenBaseChange
import CharTwo.BarFunctorMap

/-!
# Central isogenies over the ground field

The splitting comparison in the public extension takes the isogeny condition
after extension to an algebraic closure. Here we start with a central isogeny
over the ground field and prove that every scalar extension is one.
-/
namespace PhaseTwo.Clauses
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

section Flat
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]

/-- Flatness and purity on all modules survive arbitrary base change. -/
theorem faithfulBaseChange (S : Type) [CommRing S] [Algebra R S]
    (h : OrbitOpen.Faithful R T) : OrbitOpen.Faithful S (S ⊗[R] T) := by
  refine ⟨OrbitOpen.Flat.baseChange R S T h.flat, ?_⟩
  intro M _ _ x y hxy
  let := Module.restrictScalars R S M
  let := IsScalarTower.restrictScalars R S M
  apply h.pure M
  have hs := congrArg (OrbitOpen.change R S T M) hxy
  rwa [TensorProduct.mk_apply, TensorProduct.mk_apply, OrbitOpen.change_one,
    OrbitOpen.change_one] at hs

/-- Transport the module tests through an algebra equivalence. -/
theorem faithfulOfEquiv (e : S ≃ₐ[R] T) (h : OrbitOpen.Faithful R S) :
    OrbitOpen.Faithful R T := by
  let c (M : Type) [AddCommGroup M] [Module R M] :=
    TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl R M)
  refine ⟨?_, ?_⟩
  · intro M N _ _ _ _ f hf x y hxy
    have nat (z : T ⊗[R] M) : c N (f.lTensor T z) = f.lTensor S (c M z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
      | tmul t m =>
        simp only [c, LinearMap.lTensor_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    apply (c M).injective
    apply h.flat f hf
    rw [← nat, ← nat, hxy]
  · intro M _ _ x y hxy
    apply h.pure M
    have hs := congrArg (c M) hxy
    simpa only [c, TensorProduct.mk_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      AlgEquiv.toLinearEquiv_apply, map_one] using hs

end Flat

section Isogeny
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (L : Type) [Field L] [Algebra K L]

/-- Identify the scalar extension of a coordinate map with algebraic base change
along the inclusion of the second factor. -/
def coordinateBaseChange (f : B →ₐ[K] A) :
    letI : Algebra B A := f.toRingHom.toAlgebra
    letI : Algebra B (L ⊗[K] B) := Algebra.TensorProduct.rightAlgebra
    letI : Algebra (L ⊗[K] B) (L ⊗[K] A) :=
      (Algebra.TensorProduct.map (AlgHom.id L L) f).toRingHom.toAlgebra
    ((L ⊗[K] B) ⊗[B] A) ≃ₐ[L ⊗[K] B] (L ⊗[K] A) := by
  letI : Algebra B A := f.toRingHom.toAlgebra
  letI : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun k => (f.commutes k).symm
  letI : Algebra B (L ⊗[K] B) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra (L ⊗[K] B) (L ⊗[K] A) :=
    (Algebra.TensorProduct.map (AlgHom.id L L) f).toRingHom.toAlgebra
  let flip : (L ⊗[K] B) ≃ₐ[B] (B ⊗[K] L) :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm K L B).toRingEquiv)
      fun b => Algebra.TensorProduct.comm_tmul K (1 : L) b
  let a := Algebra.TensorProduct.comm B (L ⊗[K] B) A
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) flip
  let c := Algebra.TensorProduct.cancelBaseChange K B A A L
  let d := Algebra.TensorProduct.comm K A L
  refine AlgEquiv.ofRingEquiv (f := a.toRingEquiv.trans (b.toRingEquiv.trans
    (c.toRingEquiv.trans d.toRingEquiv))) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul l x =>
    change d (c (b (a ((l ⊗ₜ[K] x) ⊗ₜ[B] (1 : A))))) =
      Algebra.TensorProduct.map (AlgHom.id L L) f (l ⊗ₜ[K] x)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change d (c (b (Algebra.TensorProduct.comm B (L ⊗[K] B) A _))) = _
    rw [Algebra.TensorProduct.comm_tmul]
    change d (c (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) flip _)) = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change d (c ((1 : A) ⊗ₜ[B] (Algebra.TensorProduct.comm K L B (l ⊗ₜ[K] x)))) = _
    rw [Algebra.TensorProduct.comm_tmul]
    change Algebra.TensorProduct.comm K A L (Algebra.TensorProduct.cancelBaseChange K B A A L _) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul,
      Algebra.smul_def, mul_one]
    rfl

/-- Every ground-field central isogeny stays central after an arbitrary
field extension. The centrality test uses all test algebras. -/
theorem centralIsogeny_scalarExtension {G : AffineGroup K A} {J : AffineGroup K B}
    {π : G.Hom J} (h : CentralIsogeny π) : CentralIsogeny (π.scalarExtension L) := by
  let : Algebra B A := π.pull.toRingHom.toAlgebra
  let : Algebra B (L ⊗[K] B) := Algebra.TensorProduct.rightAlgebra
  let : Algebra (L ⊗[K] B) (L ⊗[K] A) := (π.scalarExtension L).pull.toRingHom.toAlgebra
  let e : ((L ⊗[K] B) ⊗[B] A) ≃ₐ[L ⊗[K] B] (L ⊗[K] A) :=
    coordinateBaseChange L π.pull
  refine ⟨?_, ?_, ?_⟩
  · let : Module.Finite B A := h.finite
    let := Module.Finite.base_change B (L ⊗[K] B) A
    exact Module.Finite.equiv e.toLinearEquiv
  · exact faithfulOfEquiv e (faithfulBaseChange (L ⊗[K] B) h.faithful)
  · intro R _ _ z hz
    let := Algebra.compHom R (algebraMap K L)
    let : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hc := h.central R (G.restrictPoint L R z) (by
      rw [← Hom.scalarExtension_point, hz, map_one])
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply (G.restrictPoint L R).injective
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp hc _

end Isogeny
end
end PhaseTwo.Clauses
