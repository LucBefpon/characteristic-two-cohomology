import FrobBridgeCoordinates

/-! A coordinate identity implies the square on all open sections.
A quotient of coordinate rings need not be injective. Clear a denominator
in the original open and cancel its unit germ at each point of the pullback. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
open CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R E Q : Type} [Field K] [CommRing R] [Algebra K R] [IsDomain R]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [Field Q] [Algebra K Q] {U : Set R} {ψ : Operator (openRings K E U) 1}

theorem coordinate_pull {Y : Type} [TopologicalSpace Y] {M : Y → Subalgebra K Q}
    (f : RingedMap (openRings K E U) M) {σ : Operator M 1}
    (h : ∀ r, f.app ⊤ (ψ.app ⊤ (openCoord K E U r)) =
      σ.app _ (f.app ⊤ (openCoord K E U r))) (W : Opens (zariski U))
    (s : Sec (openRings K E U) W) :
    f.app W (ψ.app W s) = σ.app _ (f.app W s) := by
  let i : W ≤ ⊤ := le_top
  let m := (restrict i).comp (openCoord K E U)
  have hc (r : R) : f.app W (ψ.app W (m r)) = σ.app _ (f.app W (m r)) := by
    change f.app W (ψ.app W (restrict i (openCoord K E U r))) =
      σ.app _ (f.app W (restrict i (openCoord K E U r)))
    rw [←ψ.natural,←f.natural,←f.natural,h,σ.natural]
  apply sec_ext
  intro x
  let y : W := ⟨f.pt x.val,x.property⟩
  obtain ⟨b,a,hb,ha⟩ := (Base.mem_iff K y.val.val _).mp (sec_mem s y)
  have eq : s * m b = m a := by
    let := (zariski U).isOpenEmbedding'.preirreducibleSpace
    apply sec_ext
    intro z
    change s.val z * algebraMap R E b = algebraMap R E a
    rw [constant_field s z y]
    exact ha
  have sq : m b ^ (2^1) * s = m (b * a) := by
    change m b ^ 2 * s = m (b * a)
    rw [map_mul,←eq,pow_two,mul_assoc,mul_comm (m b) s]
  have he := hc (b * a)
  rw [←sq,ψ.linear,map_mul,map_mul,map_pow,σ.linear] at he
  obtain ⟨u,_,hu⟩ := f.stalk (open_reps K E U) x.val
  have hn : IsUnit (germ M x (f.app W (m b))) := by
    rw [←hu W x.property]
    exact ((coord_unit_iff (K := K) (E := E) y.val.val b).mpr hb).map u
  have he' := congrArg (germ M x) he
  rw [map_mul,map_mul] at he'
  exact congrArg Subtype.val (hn.mul_right_inj.mp he')

variable [CharP K 2] {S : Type} [CommRing S] [Algebra K S] [Algebra S Q]
    [IsScalarTower K S Q] [IsFractionRing S Q] {V : Set S}
    {σ : Operator (openRings K Q V) 1} {C : R →+ R} {D : S →+ S}

theorem along_over (p : R →ₐ[K] S) (i : Set.MapsTo (comap p.toRingHom) (locus V) (locus U))
    (he : ∀ r, D (p r) = p (C r))
    (hψ : ∀ r, ψ.app ⊤ (openCoord K E U r) = openCoord K E U (C r))
    (hσ : ∀ t, σ.app ⊤ (openCoord K Q V t) = openCoord K Q V (D t)) :
    Along (overCoordinates p i E Q) (sourceEquiv σ) (sourceEquiv ψ) := by
  apply (along_iff _ _ _).mpr
  apply coordinate_pull (coordinateMap p i E Q) (σ := σ) (ψ := ψ)
  intro r
  rw [hψ,coordinateMap_app,coordinateMap_app]
  exact ((hσ (p r)).trans (congrArg (openCoord K Q V) (he r))).symm

#print axioms coordinate_pull
#print axioms along_over

end
end FrobBridge
