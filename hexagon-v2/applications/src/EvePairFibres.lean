import EvePairTopology
import CharTwo.VertexCommonPoint

/-!
# Points of the overlap

Two primes over the same prime have a common test after first forming
their residue fields and then tensoring those over the base residue field.
This uses no separation or sobriety of the receiving topological space.
-/
namespace EvePair
open PrimeSpectrum CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K R S T Y : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    [TopologicalSpace Y] {P : LRS K Y} {U : Set R}

/-- Equality on affine tests of the kernel pair of the specified map. -/
def Overlaps (w : Test K U S) (f : Hom (Spec K S) P) : Prop :=
  ∀ {T : Type} [CommRing T] [Algebra K T] (u v : S →ₐ[K] T),
    u.comp w.val = v.comp w.val → f.comp (Spec.map u) = f.comp (Spec.map v)

/-- One test suffices for the entire relation. -/
theorem overlaps_iff_tensor (w : Test K U S) (f : Hom (Spec K S) P) :
    Overlaps w f ↔
      letI := w.val.toAlgebra
      letI : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (w.val.commutes k).symm
      let l := (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := S)).restrictScalars K
      let r := (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).restrictScalars K
      f.comp (Spec.map l) = f.comp (Spec.map r) := by
  let := w.val.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (w.val.commutes k).symm
  have c := cartesian_of_tensor w.val w.val
  constructor
  · intro h
    exact h _ _ c.square
  intro e T _ _ u v he
  obtain ⟨g,⟨hu,hv⟩,_⟩ := c.lift u v he
  rw [←hu,←hv]
  exact (congrArg (Hom.comp f) ((Spec.chart K S).map_comp _ g)).symm.trans
    ((congrArg (fun k => Hom.comp k (Spec.map g)) e).trans
      (congrArg (Hom.comp f) ((Spec.chart K S).map_comp _ g)))

section
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]

private theorem field_amalgamation (p : R →ₐ[K] E) (q : R →ₐ[K] L)
    (e : ∀ r, p r = 0 ↔ q r = 0) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (_ : Nontrivial T)
      (u : E →ₐ[K] T) (v : L →ₐ[K] T), u.comp p = v.comp q := by
  let I := RingHom.ker p.toRingHom
  let B := R ⧸ I
  let a := Ideal.Quotient.liftₐ I p (fun _ h => h)
  let b := Ideal.Quotient.liftₐ I q (fun r h => (e r).mp h)
  have ha : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hb : Function.Injective b := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((e r).mpr hz)
  let : IsDomain B := Function.Injective.isDomain a ha
  let F := FractionRing B
  let i : F →+* E := IsFractionRing.lift (g := a.toRingHom) ha
  let j : F →+* L := IsFractionRing.lift (g := b.toRingHom) hb
  let := i.toAlgebra
  let := j.toAlgebra
  have hi (z : B) : algebraMap F E (algebraMap B F z) = a z :=
    IsFractionRing.lift_algebraMap (g := a.toRingHom) ha z
  have hj (z : B) : algebraMap F L (algebraMap B F z) = b z :=
    IsFractionRing.lift_algebraMap (g := b.toRingHom) hb z
  let : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K B F,hi,a.commutes]
  let : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K B F,hj,b.commutes]
  let u : E →ₐ[F] E ⊗[F] L := Algebra.TensorProduct.includeLeft
  let v : L →ₐ[F] E ⊗[F] L := Algebra.TensorProduct.includeRight
  refine ⟨E ⊗[F] L,_,_,CharTwo.Vertex.tensor_nontrivial,u.restrictScalars K,
    v.restrictScalars K,AlgHom.ext fun r => ?_⟩
  change u (a (Ideal.Quotient.mk I r)) = v (b (Ideal.Quotient.mk I r))
  rw [←hi,←hj,u.commutes,v.commutes]

private theorem contracted_residue {x : PrimeSpectrum S} {u : S →ₐ[K] E}
    (hu : ∀ a, u a = 0 ↔ a ∈ x.asIdeal) (l : E →ₐ[K] T) (z : PrimeSpectrum T) :
    comap (l.comp u).toRingHom z = x := by
  apply PrimeSpectrum.ext
  ext s
  change l (u s) ∈ z.asIdeal ↔ _
  rw [←hu]
  constructor
  · intro h
    by_contra hn
    exact z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem h ((isUnit_iff_ne_zero.mpr hn).map l))
  intro h
  rw [h,map_zero]
  exact z.asIdeal.zero_mem

end

variable {w : Test K U S} {f : Hom (Spec K S) P}

theorem Overlaps.fibre (h : Overlaps w f) (x y : PrimeSpectrum S)
    (e : (asMap w).pt x = (asMap w).pt y) : f.pt x = f.pt y := by
  obtain ⟨E,_,_,p,hp⟩ := residue_test K x
  obtain ⟨L,_,_,q,hq⟩ := residue_test K y
  have eq : ∀ r, (p.comp w.val) r = 0 ↔ (q.comp w.val) r = 0 := by
    intro r
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hp,hq]
    change r ∈ ((asMap w).pt x).val.asIdeal ↔ r ∈ ((asMap w).pt y).val.asIdeal
    rw [e]
  obtain ⟨T,_,_,_,l,r,he⟩ := field_amalgamation _ _ eq
  obtain ⟨I,hI⟩ := Ideal.exists_maximal T
  let z : PrimeSpectrum T := ⟨I,hI.isPrime⟩
  have heq := congrArg (fun k => Hom.pt k z) (h (l.comp p) (r.comp q) he)
  change f.pt (comap (l.comp p).toRingHom z) = f.pt (comap (r.comp q).toRingHom z) at heq
  rwa [contracted_residue hp,contracted_residue hq] at heq

theorem Overlaps.points (h : Overlaps w f) (hf : FlatMap w.val)
    (hs : Function.Surjective (asMap w).pt) :
    ∃ l : zariski U → Y, Continuous l ∧ ∀ x, l ((asMap w).pt x) = f.pt x := by
  obtain ⟨s,hs'⟩ := hs.hasRightInverse
  have he : (f.pt ∘ s) ∘ (asMap w).pt = f.pt := funext fun x => h.fibre _ _ (hs' _)
  exact ⟨f.pt ∘ s,continuous_of_cover hf hs (he.symm ▸ f.cont),congrFun he⟩

#print axioms overlaps_iff_tensor
#print axioms Overlaps.fibre
#print axioms Overlaps.points

end
end EvePair
