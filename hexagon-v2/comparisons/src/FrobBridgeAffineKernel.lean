import FrobBridgeSpectrum
import FrobBridgeLiftCriterion
import FrobBridgeIdealMaps

/-! Kernels on all opens, including an empty inverse image. For integral
spectra the ideal of sections vanishing everywhere is zero. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace PrimeSpectrum Char2Atlas QuotAtlas Space
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

theorem range_ideal_iff {X Y : Space} (f : X ⟶ Y) (U : Opens Y.pts) (s : Y.obj U) :
    s ∈ Y.ideal (Set.range f.pt) U ↔
      f.app U s ∈ X.ideal Set.univ (preimage f.cont U) := by
  refine ⟨ideal_pull f (W := Set.univ) (Z := Set.range f.pt) (fun x _ => ⟨x,rfl⟩),fun h => mem_ideal.mpr ?_⟩
  rintro ⟨y,hy⟩ ⟨x,rfl⟩
  have ht := mem_ideal.mp h ⟨x,hy⟩ (Set.mem_univ _)
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at ht ⊢
  intro hu
  apply ht
  exact (stalkMap_germ f x hy s) ▸ hu.map (stalkMap f x)

theorem kernel_range {X Y : Space} (f : X ⟶ Y)
    (hr : ∀ (V : Opens X.pts) (t : X.obj V), t ∈ X.ideal Set.univ V → t = 0)
    (U : Opens Y.pts) :
    RingHom.ker (f.app U) = Y.ideal (Set.range f.pt) U := by
  ext s
  rw [RingHom.mem_ker,range_ideal_iff]
  exact ⟨fun h => h.symm ▸ (X.ideal _ _).zero_mem,hr _ _⟩

variable {K S Q : Type} [Field K] [CharP K 2] [CommRing S] [Algebra K S] [IsDomain S]
    [Field Q] [Algebra K Q] [Algebra S Q] [IsScalarTower K S Q] [IsFractionRing S Q]

theorem spectrum_reduced (V : Opens (PrimeSpectrum S)) (t : Sec (Base.rings K S Q) V)
    (ht : t ∈ (spectrum K S Q).ideal Set.univ V) : t = 0 := by
  apply sec_ext
  intro y
  have hx : (⊥ : PrimeSpectrum S) ∈ V :=
    ((le_iff_specializes ⊥ y.val).mp bot_le).mem_open V.isOpen y.property
  let x : V := ⟨⊥,hx⟩
  have hm := mem_ideal.mp ht x (Set.mem_univ _)
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] at hm
  change t.val y = 0
  rw [constant_field t y x]
  by_contra hn
  obtain ⟨b,a,hb,he⟩ := (Base.mem_iff K x.val _).mp (sec_mem t x)
  have ha : a = 0 := Base.nonunit_mul (p := x.val) (z := germ (Base.rings K S Q) x t) hm he
  rw [ha,map_zero] at he
  exact mul_ne_zero hn (mt IsFractionRing.to_map_eq_zero_iff.mp (show b ≠ 0 from hb)) he

theorem spectrumMap_kernel {R E : Type} [CommRing R] [Algebra K R] [Field E]
    [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    (p : R →ₐ[K] S) (U : Opens (spectrum K R E).pts) :
    RingHom.ker ((spectrumMap E Q p).app U) =
      (spectrum K R E).ideal (Set.range (comap p.toRingHom)) U := by
  have e := kernel_range (spectrumMap E Q p) spectrum_reduced U
  exact e.trans (congrArg (fun g => (spectrum K R E).ideal (Set.range g) U) (spectrumMap_pt E Q p))

#print axioms range_ideal_iff
#print axioms kernel_range
#print axioms spectrum_reduced
#print axioms spectrumMap_kernel

end
end FrobBridge
