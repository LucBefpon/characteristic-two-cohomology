import CharTwo.CartanBound
import CharTwo.IntegralAmbient

/-!
# Finite generation of the self-dual Cartan algebra

The lattice may have arbitrary index. Take all indecomposable self-dual
dominant characters and a basis of each of their induced modules. The
valuative argument proves integrality over these generators. Generic
specialization and normalization inside the original coordinate algebra
then prove finite generation, without a multiplication-surjectivity
hypothesis or a proper-coherence theorem.
-/
namespace CharTwo.AffineGroup.Flag.Data.OrdinaryData
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  (p : d.OrdinaryData)

omit [CharP K 2] in
include p in
theorem finite_generators :
    ∃ D : Subalgebra K d.Cartan, Algebra.FiniteType K D ∧
      ∀ i ∈ d.atoms, ∀ a : d.cartanFamily.space i, d.cartanFamily.incl i a ∈ D := by
  classical
  let : Finite ↥d.atoms := d.atoms_finite.to_subtype
  let : ∀ i, Module.Finite K (d.cartanFamily.space i) := fun i => p.finite i.val
  let b (i : d.Λ) := Module.finBasis K (d.cartanFamily.space i)
  let J := Σ i : d.atoms, Fin (Module.finrank K (d.cartanFamily.space i.val))
  let f : J → d.Cartan := fun t => d.cartanFamily.incl t.1.val (b _ t.2)
  let D := Algebra.adjoin K (Set.range f)
  refine ⟨D,Algebra.FiniteType.adjoin_of_finite (Set.finite_range _),?_⟩
  intro i hi a
  rw [← (b i).sum_repr a,map_sum]
  apply D.sum_mem
  intro k _
  rw [map_smul]
  exact D.smul_mem (Algebra.subset_adjoin ⟨⟨⟨i,hi⟩,k⟩,rfl⟩) _

variable [IsDomain A] (h : p.parameters.RootSpaces) (hc : F.T.SelfCentralizing) (hr : d.NoDouble)

include h hc hr

theorem integral (D : Subalgebra K d.Cartan)
    (hd : ∀ i ∈ d.atoms, ∀ a : d.cartanFamily.space i, d.cartanFamily.incl i a ∈ D) :
    Algebra.IsIntegral D d.Cartan := by
  let L := FractionRing A
  let j := IsScalarTower.toAlgHom K A L
  have hj : Function.Injective j := IsFractionRing.injective A L
  let f := j.comp (d.asFunction p.separates)
  have hf : Function.Injective f := hj.comp (d.asFunction_injective p.separates)
  let := (f.comp D.val).toRingHom.toAlgebra
  let : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq (fun c => ((f.comp D.val).commutes c).symm)
  constructor
  intro x
  apply RingHom.IsIntegralElem.of_map (g := f.toRingHom) hf
  change IsIntegral D (f x)
  apply Valuative.integral
  intro V hv
  have ha : ∀ i ∈ d.atoms, ∀ x ∈ d.inducedSpace i.val, j x ∈ V.restrictScalars K := by
    intro i hi y hy
    let a : d.cartanFamily.space i := ⟨G.regular y,hy⟩
    have he := V.algebraMap_mem ⟨_,hd i hi a⟩
    change j (d.asFunction p.separates (d.cartanFamily.incl i a)) ∈ V at he
    rw [show d.asFunction p.separates (d.cartanFamily.incl i a) = y from
      d.asFunction_of_mem p.separates (i := i) hy] at he
    exact he
  induction x using d.cartanFamily.induction with
  | zero => rw [map_zero]; exact V.zero_mem
  | add _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
  | hom i a =>
    exact p.bounded j hj (V.restrictScalars K) hv ha h hc hr (i := i)
      (d.asFunction_mem p.separates i a)

theorem cartan_finiteType : Algebra.FiniteType K d.Cartan := by
  obtain ⟨D,hD,hd⟩ := p.finite_generators
  let := Function.Injective.isDomain (d.asFunction p.separates)
    (d.asFunction_injective p.separates)
  let := p.integral h hc hr D hd
  exact Normalization.finiteType D _ (d.asFunction_injective p.separates)

end
end CharTwo.AffineGroup.Flag.Data.OrdinaryData
