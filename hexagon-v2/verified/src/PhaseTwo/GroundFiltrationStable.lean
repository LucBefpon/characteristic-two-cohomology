import PhaseTwo.GroundFiltrationAlgebra
import PhaseTwo.HeightKernelSpace

/-! # Geometric stability reflects to every coefficient operator over the ground field -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open UpperField
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {i : R →+* S}


open Representation HeightField CharTwo.Symbol

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem scalar_zero {P : Submodule K M} {u : M →ₗ[K] K} (hu : P.map u = ⊥)
    {x : L ⊗[K] M} (hx : x ∈ P.baseChange L) : scalar L u x = 0 := by
  obtain ⟨z,rfl⟩ := hx
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | tmul c y =>
    have hz : u y.val ∈ P.map u := ⟨y.val,y.property,rfl⟩
    rw [hu,Submodule.mem_bot] at hz
    rw [LinearMap.baseChange_tmul,scalar_tmul]
    change u y.val • c = 0
    rw [hz,zero_smul]

variable [Algebra.FiniteType K A]

theorem Form.stable (p : Form V Z) (s : G.Smooth) {P : Submodule K M}
    (h : ∀ g x, p.e x ∈ P.baseChange L → p.e (Z.onPoints g x) ∈ P.baseChange L) :
    V.CoeffStable P := by
  intro u x hx
  by_contra hn
  obtain ⟨f,hf,hg⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hc : V.coeff f x = 0 := by
    apply GroundSection.evaluate_injective (L := L) s
    rw [map_zero]
    funext g
    rw [GroundSection.evaluate_apply,V.coeff_test]
    have he := h g (p.e.symm ((1:L) ⊗ₜ[K] x)) (by
      rw [p.e.apply_symm_apply]
      exact ⟨(1:L) ⊗ₜ[K] (⟨x,hx⟩ : P),rfl⟩)
    rw [p.act,p.e.apply_symm_apply] at he
    exact scalar_zero hg he
  apply hf
  rw [← V.coeff_eval,hc,map_zero]

variable {X : G.frobeniusTwist.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (p : Geometric X Y i)

theorem form_mem (P : Submodule K R) (x : Untwist L S) :
    (algebraForm p).e x ∈ P.baseChange L ↔ x ∈ Untwist.sub (extendSpace p.scalar P) := by
  change p.scalar.equiv.symm x.val ∈ P.baseChange L ↔ x.val ∈ extendSpace p.scalar P
  constructor
  · intro hx
    exact ⟨_,hx,p.scalar.equiv.apply_symm_apply _⟩
  rintro ⟨y,hy,he⟩
  change p.scalar.equiv y = x.val at he
  rwa [← he,p.scalar.equiv.symm_apply_apply]

theorem stable (s : G.Smooth) {P : Submodule K R}
    (h : Weights.Stable p.ordinary.rep.onPoints (Untwist.sub (extendSpace p.scalar P))) :
    X.rep.CoeffStable P := by
  apply (algebraForm p).stable s
  exact fun g x hx => (form_mem p P _).mpr (h g x ((form_mem p P _).mp hx))

end
end PhaseTwo.GroundFiltration
