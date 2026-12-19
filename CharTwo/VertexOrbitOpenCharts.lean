import CharTwo.VertexOrbitOpenCartesian

/-!
# The represented open functor and its principal affine charts

A test point factors through the open if and only if every prime in
its source maps there. The affine chart D(s) is represented by B[1/s].
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open PrimeSpectrum

def locus (U : Set B) : Set (PrimeSpectrum B) := (zeroLocus U)ᶜ

theorem open_locus (U : Set B) : IsOpen (locus U) := (isClosed_zeroLocus U).isOpen_compl

theorem locus_eq (U : Set B) :
    locus U = ⋃ s ∈ U, (basicOpen s : Set (PrimeSpectrum B)) := by
  ext q
  simp only [locus,Set.mem_compl_iff,mem_zeroLocus,Set.not_subset,Set.mem_iUnion]
  constructor
  · rintro ⟨a,ha,hh⟩
    exact ⟨a,ha,(mem_basicOpen a q).mpr hh⟩
  rintro ⟨a,ha,hh⟩
  exact ⟨a,ha,(mem_basicOpen a q).mp hh⟩

theorem covers_iff (p : B →ₐ[K] S) (U : Set B) :
    Covers p U ↔ ∀ q : PrimeSpectrum S, comap p.toRingHom q ∈ locus U := by
  constructor
  · intro h q e
    have hc : U ⊆ (comap p.toRingHom q).asIdeal := (mem_zeroLocus _ _).mp e
    have he : Ideal.span (p '' U) ≤ q.asIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨s,hs,rfl⟩
      exact hc hs
    exact q.isPrime.ne_top (top_unique (h ▸ he))
  intro h
  by_contra e
  obtain ⟨M,hM,he⟩ := Ideal.exists_le_maximal _ e
  exact h ⟨M,hM.isPrime⟩ ((mem_zeroLocus _ _).mpr fun s hs =>
    he (Ideal.subset_span ⟨s,hs,rfl⟩))

abbrev Test (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] (U : Set B)
    (S : Type) [CommRing S] [Algebra K S] := {p : B →ₐ[K] S // Covers p U}

variable {U : Set B} {s : B}

def push (f : S →ₐ[K] T) (p : Test K U S) : Test K U T := ⟨f.comp p.val,p.property.comp f⟩

def principal (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B]
    {U : Set B} {s : B} (hs : s ∈ U) (S : Type) [CommRing S] [Algebra K S] :
    (Localization.Away s →ₐ[K] S) ≃ {p : Test K U S // IsUnit (p.val s)} := by
  let L := Localization.Away s
  let j := IsScalarTower.toAlgHom K B L
  have hj : IsUnit (j s) := IsLocalization.Away.algebraMap_isUnit s
  let F : (L →ₐ[K] S) → {p : Test K U S // IsUnit (p.val s)} :=
    fun f => ⟨⟨f.comp j,Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨s,hs,rfl⟩) (hj.map f)⟩,hj.map f⟩
  let H (q : {p : Test K U S // IsUnit (p.val s)}) : L →ₐ[K] S :=
    { IsLocalization.Away.lift s (g := q.val.val.toRingHom) q.property with
      commutes' := fun k => by
        rw [IsScalarTower.algebraMap_apply K B L]
        exact (IsLocalization.Away.lift_eq s (S := L) (g := q.val.val.toRingHom)
          q.property _).trans (q.val.val.commutes k) }
  have he (q : {p : Test K U S // IsUnit (p.val s)}) (b : B) : H q (j b) = q.val.val b :=
    IsLocalization.Away.lift_eq s (g := q.val.val.toRingHom) q.property b
  refine ⟨F,H,fun f => ?_,fun q => Subtype.ext (Subtype.ext (AlgHom.ext (he q)))⟩
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  exact RingHom.ext (he (F f))

theorem principal_natural (hs : s ∈ U) (p : Localization.Away s →ₐ[K] S) (v : S →ₐ[K] T) :
    (principal K hs T (v.comp p)).val = push v (principal K hs S p).val := rfl

theorem finite_charts [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain A]
    {i : B →ₐ[K] A} (hi : Function.Injective i) (h : Covers i (charts i)) :
    ∃ V : Finset B, (V : Set B) ⊆ charts i ∧ Covers i V ∧
      ∀ {W : Type} [CommRing W] [Algebra K W] (p : B →ₐ[K] W),
        Covers p (charts i) ↔ Covers p V := by
  obtain ⟨V,hV,hc⟩ := h.finite
  refine ⟨V,hV,hc,?_⟩
  intro W _ _ p
  constructor
  · intro hp
    obtain ⟨T,_,_,u,v,hu,hv⟩ := exists_cartesian hi h hp
    apply hu.detect
    rw [hv.square]
    exact hc.comp v
  intro hp
  exact top_unique ((show ⊤ ≤ Ideal.span (p '' (V : Set B)) from le_of_eq hp.symm).trans
    (Ideal.span_mono (Set.image_mono hV)))

end
end CharTwo.OrbitOpen
