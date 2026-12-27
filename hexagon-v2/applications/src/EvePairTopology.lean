import EvePairBaseChange
import CharTwo.LocalGoingDown

/-!
# Quotient topology for the flat cover

A saturated closed set on Spec S is cut out, relative to the image, by
the contraction of its vanishing ideal. The key step lifts a generalization
through a prescribed prime. We derive it from the released flatness test
by tensoring with the prime quotient.
-/
namespace EvePair
open TopologicalSpace PrimeSpectrum CharTwo.OrbitOpen QuotAtlas TargetBridge
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- Cancel a nonzero scalar of R/p on (R/p) ⊗ S, then map to S/x. -/
theorem flat_cancel_prime (h : Flat R S) (p : Ideal R) [hp : p.IsPrime] (x : Ideal S)
    (hx : p ≤ Ideal.under R x) {r : R} (hr : r ∉ p) {b : S}
    (he : algebraMap R S r * b ∈ p.map (algebraMap R S)) : b ∈ x := by
  let B := R ⧸ p
  let T := B ⊗[R] S
  let v : S →ₐ[R] T := Algebra.TensorProduct.includeRight
  have kill : p.map (algebraMap R S) ≤ RingHom.ker v.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v (algebraMap R S a) = 0
    rw [v.commutes,IsScalarTower.algebraMap_apply R B T]
    exact (congrArg (algebraMap B T) (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero _)
  have hz : v (algebraMap R S r * b) = 0 := kill he
  rw [map_mul,v.commutes,IsScalarTower.algebraMap_apply R B T,mul_comm] at hz
  have hb : v b = 0 := by
    apply Ideal.mem_bot.mp
    refine flat_annihilator (Flat.baseChange R B S h) ?_ hz
    intro a ha
    have hn : algebraMap R B r ≠ 0 := fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
    rw [(mul_eq_zero.mp ha).resolve_right hn,map_zero]
    exact Ideal.zero_mem _
  let u : B →ₐ[R] S ⧸ x := Ideal.Quotient.liftₐ p (Algebra.ofId R (S ⧸ x)) (by
    intro a ha
    change algebraMap R (S ⧸ x) a = 0
    rw [IsScalarTower.algebraMap_apply R S (S ⧸ x)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx ha))
  let f := Algebra.TensorProduct.lift u (Ideal.Quotient.mkₐ R x) (fun _ _ => Commute.all _ _)
  have hf : f (v b) = Ideal.Quotient.mk x b := by
    change f ((1 : B) ⊗ₜ[R] b) = _
    unfold f
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hf.symm.trans ((congrArg f hb).trans (map_zero _)))

/-- Lift a generalization through the specified point of the flat source. -/
theorem flat_generalization (h : Flat R S) (p : PrimeSpectrum R) (x : PrimeSpectrum S)
    (hx : p.asIdeal ≤ Ideal.under R x.asIdeal) :
    ∃ y : PrimeSpectrum S, y.asIdeal ≤ x.asIdeal ∧ comap (algebraMap R S) y = p := by
  let B := CharTwo.Local.outsideProduct p.asIdeal x.asIdeal
  have hd : Disjoint (↑(p.asIdeal.map (algebraMap R S)) : Set S) (↑B : Set S) := by
    rw [Set.disjoint_left]
    rintro _ e ⟨r,hr,b,hb,rfl⟩
    exact hb (flat_cancel_prime h p.asIdeal x.asIdeal hx hr e)
  obtain ⟨y,hy,hle,hd'⟩ := Ideal.exists_le_prime_disjoint _ B hd
  rw [Set.disjoint_left] at hd'
  refine ⟨⟨y,hy⟩,?_,PrimeSpectrum.ext (le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hle))⟩
  · intro b hb
    by_contra hn
    exact hd' hb ⟨1,p.isPrime.one_notMem,b,hn,by rw [map_one,one_mul]⟩
  intro r hr
  by_contra hn
  exact hd' hr ⟨r,hn,1,x.isPrime.one_notMem,by rw [mul_one]⟩

end

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {U : Set R} {w : Test K U S}

/-- Equation for the saturated closed sets, expressed as a preimage
under the map to the open. -/
theorem closed_descent (h : FlatMap w.val) (hs : Function.Surjective (asMap w).pt)
    (C : Set (zariski U)) (hc : IsClosed ((asMap w).pt ⁻¹' C)) :
    C = Subtype.val ⁻¹' zeroLocus (Ideal.comap w.val.toRingHom
      (vanishingIdeal ((asMap w).pt ⁻¹' C)) : Set R) := by
  let I := vanishingIdeal ((asMap w).pt ⁻¹' C)
  have he : zeroLocus (I : Set S) = (asMap w).pt ⁻¹' C :=
    (zeroLocus_vanishingIdeal_eq_closure _).trans hc.closure_eq
  ext z
  obtain ⟨x,rfl⟩ := hs z
  constructor
  · intro hx
    exact (mem_zeroLocus _ _).mpr (fun _ hr => (mem_vanishingIdeal _ _).mp hr x hx)
  intro hx
  have le : Ideal.comap w.val.toRingHom I ≤ (comap w.val.toRingHom x).asIdeal :=
    (mem_zeroLocus _ _).mp hx
  let T := (comap w.val.toRingHom x).asIdeal.primeCompl.map w.val
  have hd : Disjoint (I : Set S) (T : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ht ⟨r,hr,rfl⟩
    exact hr (le ht)
  obtain ⟨J,hJ,hIJ,hdis⟩ := Ideal.exists_le_prime_disjoint I T hd
  let y : PrimeSpectrum S := ⟨J,hJ⟩
  have hy : (comap w.val.toRingHom y).asIdeal ≤ (comap w.val.toRingHom x).asIdeal := by
    intro r hr
    by_contra hn
    exact Set.disjoint_left.mp hdis hr ⟨r,hn,rfl⟩
  let := w.val.toAlgebra
  obtain ⟨t,ht,et⟩ := flat_generalization h (comap w.val.toRingHom y) x hy
  have e : (asMap w).pt t = (asMap w).pt y := Subtype.ext et
  have hty : t ∈ zeroLocus (I : Set S) := by
    rw [he]
    change (asMap w).pt t ∈ C
    rw [e]
    exact show y ∈ (asMap w).pt ⁻¹' C from he ▸ (mem_zeroLocus y (I : Set S)).mpr hIJ
  have htx : x ∈ zeroLocus (I : Set S) := (mem_zeroLocus _ _).mpr
    (fun _ ha => ht ((mem_zeroLocus _ _).mp hty ha))
  rwa [he] at htx

theorem continuous_of_cover {Y : Type} [TopologicalSpace Y]
    (h : FlatMap w.val) (hs : Function.Surjective (asMap w).pt)
    {f : zariski U → Y} (hf : Continuous (f ∘ (asMap w).pt)) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro C hc
  rw [closed_descent h hs (f ⁻¹' C) (hc.preimage hf)]
  exact (isClosed_zeroLocus _).preimage continuous_subtype_val

#print axioms flat_cancel_prime
#print axioms flat_generalization
#print axioms closed_descent
#print axioms continuous_of_cover

end
end EvePair
