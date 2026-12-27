import QuotAtlasChartAction

/-! The quotient is itself an admissible atlas target. The resulting
action is the restriction of the coaction, with no ambient action as an
extra premise. Every is the unchanged quantifier of Char2Atlas. -/
namespace QuotAtlas
open TopologicalSpace PrimeSpectrum Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K R A E : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {j : R →ₐ[K] A} {X : G.AlgebraAction R}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}

def Realized (red : G.Reductive) (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  let W := zariski (charts j)
  Charted K (charts j) ∧
    ∀ (E : Type) [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E],
      letI := productDomain red E
      letI : ∀ x, IsLocalRing (openRings K E (charts j) x) :=
        fun x => Base.localRings K R E x.val
      let o := openId (Base.rings K R E) W
      (∀ (T : Subalgebra K E) [Algebra R T] [IsScalarTower K R T] [IsScalarTower R T E]
        (b : R), b ∈ charts j → ∀ [IsLocalization.Away b T], Product.HasMap X o T) ∧
      ∃ hs : (Base.action X E).Invariant ⊤ (W : Set (PrimeSpectrum R)),
        ∀ P : ∀ (Y : Type) [TopologicalSpace Y] (L : Y → Subalgebra K E)
          [∀ y, IsLocalRing (L y)] (O : Opens Y),
          Identification L (Base.rings K R E) O → Action X L → Prop,
          Every red X E P → P W (openRings K E (charts j)) ⊤ o ((Base.action X E).onOpen hs)

theorem realized [IsDomain R] [Algebra.FiniteType K R] [IsIntegrallyClosed R]
    (red : G.Reductive) (hi : Function.Injective j)
    (m : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j) :
    Realized red X j := by
  let := red.domain
  have image := spectrum_image hi hc
  obtain ⟨ir,compact,_⟩ := open_geometry (K := K) image
  have cf := charted K ir compact
  refine ⟨cf,?_⟩
  intro E _ _ _ _ _
  let := productDomain red E
  let W := zariski (charts j)
  let o := openId (Base.rings K R E) W
  let := fun x : W => Base.localRings K R E x.val
  have hs := invariant_image (E := E) hj image
  refine ⟨fun T _ _ _ _ hb _ => chart_action T m hj hb,hs,?_⟩
  intro P h
  obtain ⟨irr,L,cover⟩ := cf
  obtain ⟨T,alg,tower,tower',loc,frac,norm,ft,a,_,_,_,dom⟩ := cover E
  let c : ∀ i : L, Affine (openRings K E (charts j)) (T i) :=
    fun i => affineChart (charts j) i.val.val i.val.property.1 (T i)
  have cv (x : W) : ∃ i, x ∈ (c i).domain := by
    obtain ⟨i,hx⟩ := a.covers x
    exact ⟨i,(affineChart_mem i.val.property.1 (T i) x).mpr ((dom i x).mp hx)⟩
  have sep : ClosedDiagonal c := fun i k => chart_closed i.val.property.1 k.val.property.1
  have ext (i : L) : Product.Extends X (openRings K E (charts j)) (T i) :=
    Product.of_map o (open_reps K E (charts j)) (chart_action (T i) m hj i.val.property.1)
  obtain ⟨x,hx⟩ := ir.nonempty
  obtain ⟨α,hu,hp⟩ := h W L _ T c cv ⊤ o ⟨⟨x,hx⟩,trivial⟩ sep ext
  rw [hu ((Base.action X E).onOpen hs)]
  exact hp

#print axioms realized

end
end QuotAtlas
