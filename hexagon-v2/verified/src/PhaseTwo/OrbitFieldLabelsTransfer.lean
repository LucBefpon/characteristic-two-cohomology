import PhaseTwo.OrbitFieldLabelsTower
import PhaseTwo.OrbitFieldLabelsOrbit
import PhaseTwo.AutoLift

/-! An orbit in a field tower may be tested in the direct or iterated model. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open OrbitField OrbitFieldSplit HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 860000
variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {E D U : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [CommRing D] [Algebra E D] [CommRing U] [Algebra L U]
    {i : B →+* D} {k : D →+* U} (v : Scalar.Extends K E i) (w : Scalar.Extends E L k)
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {T : (G.extendField E).AlgebraAction D}
    {Z : ((G.extendField E).extendField L).AlgebraAction U}
    (hx : FieldTest.Compatible h X Y)
    (ht : FieldTest.Compatible v X T) (hz : FieldTest.Compatible w T Z)
include hx ht hz

theorem transfer_point (I : Ideal D) {p : C →ₐ[L] L} {q : U →ₐ[L] L}
    (hp : ∀ b, p (j b) = q (k (i b))) :
    I.map (transition h v w) = Orbit.ideal Y p ↔ I.map k = Orbit.ideal Z q := by
  let f := models (compose v w) h
  have hm (u : U) : f u ∈ I.map (transition h v w) ↔ u ∈ I.map k := by
    rw [transition,← Ideal.map_map]
    exact Ideal.apply_mem_of_equiv_iff (f := f.toRingEquiv)
  have hy (u : U) : f u ∈ Orbit.ideal Y p ↔ u ∈ Orbit.ideal Z q := by
    rw [← along_ideal (G.towerIso E L)]
    change Y.orbitAt p (f u) = 0 ↔ (Z.alongHom (G.towerIso E L).hom).orbitAt q u = 0
    rw [← orbit_models (compose v w) (compose_compatible v w ht hz) h hx
      (p := q) (q := p) (fun b => (hp b).symm)]
    rfl
  constructor
  · intro he
    ext u
    rw [← hm,← hy,he]
  intro he
  ext x
  obtain ⟨u,rfl⟩ := f.surjective x
  rw [hm,hy,he]

theorem transfer_geometric (I : Ideal D) :
    IsGeometric (transition h v w) Y I ↔ IsGeometric k Z I := by
  let f := models (compose v w) h
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p.comp f.toAlgHom, (transfer_point h v w hx ht hz I (p := p) ?_).mp hp⟩
    intro b
    exact congrArg p (models_apply (compose v w) h b).symm
  rintro ⟨q,hq⟩
  refine ⟨q.comp f.symm.toAlgHom, (transfer_point h v w hx ht hz I (q := q) ?_).mpr hq⟩
  intro b
  exact congrArg q (f.symm_apply_eq.mpr (models_apply (compose v w) h b).symm)

theorem geometric_translate [IsAlgClosed L] (σ : E ≃ₐ[K] E) (I : Ideal D)
    (hi : IsGeometric k Z I) : IsGeometric k Z (translate v σ I) := by
  obtain ⟨τ,he⟩ := AutoLift.exists_lift L σ
  obtain ⟨p,hp⟩ := (transfer_geometric h v w hx ht hz I).mpr hi
  let q := FieldTest.lift h (τ.toAlgHom.comp (h.point p))
  refine (transfer_geometric h v w hx ht hz _).mp ⟨q,?_⟩
  rw [← translate_transition h v w σ τ he,hp]
  exact orbit_translate h τ hx (fun a => FieldTest.lift_apply h _ a)

end
end PhaseTwo.OrbitFieldLabels
