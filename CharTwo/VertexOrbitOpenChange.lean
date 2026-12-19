import CharTwo.VertexOrbitOpenBasis

/-!
# Changing scalars in a family of monomials

The same calculation handles automorphisms of the two rings in a map,
and a localization where finitely many coefficients can simultaneously
be lifted after multiplying by one unit.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
variable {I A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra B A] [Algebra C D] {v : I → A}

theorem send_span (l : B →+* C) (m : A →+* D)
    (hl : ∀ b a, m (b • a) = l b • m a) {x : A}
    (hx : x ∈ Submodule.span B (Set.range v)) :
    m x ∈ Submodule.span C (Set.range (m ∘ v)) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul b _ _ hx => rw [hl]; exact Submodule.smul_mem _ _ hx

theorem send_independent (l : B →+* C) (m : A →+* D)
    (hl : ∀ b a, m (b • a) = l b • m a) (hm : Function.Injective m)
    (hc : ∀ T : Finset I, ∀ g : I → C, ∃ c : C, IsUnit c ∧
      ∃ b : I → B, ∀ i ∈ T, c * g i = l (b i))
    (hi : LinearIndependent B v) : LinearIndependent C (m ∘ v) := by
  refine linearIndependent_iff'.mpr fun T g he i hit => ?_
  obtain ⟨c,hu,b,hb⟩ := hc T g
  have hz : (∑ j ∈ T, b j • v j) = 0 := by
    apply hm
    rw [map_sum,map_zero]
    refine Eq.trans ?_ ((congrArg (c • ·) he).trans (smul_zero _))
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hl,←hb j hj,mul_smul]; rfl
  apply hu.mul_right_eq_zero.mp
  rw [hb i hit,linearIndependent_iff'.mp hi T b hz i hit,map_zero]

theorem BasisOn.equiv {s : B} (h : BasisOn B A s)
    (l : B ≃+* C) (m : A ≃+* D) (hl : ∀ b a, m (b • a) = l b • m a) :
    BasisOn C D (l s) := by
  obtain ⟨I,v,hi,hv⟩ := h
  refine ⟨I,m.toRingHom ∘ v,send_independent l.toRingHom m.toRingHom hl m.injective
    (fun _ g => ⟨1,isUnit_one,l.symm ∘ g,fun i _ => (one_mul _).trans
      (l.apply_symm_apply _).symm⟩) hi,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := m.surjective y
  obtain ⟨n,hx⟩ := hv x
  refine ⟨n,?_⟩
  rw [←map_pow,←hl]
  exact send_span l.toRingHom m.toRingHom hl hx

omit [Algebra B A] [Algebra C D] in
theorem common_denominator (s : B) (T : Finset I) (g : I → Localization.Away s) :
    ∃ c : Localization.Away s, IsUnit c ∧
      ∃ b : I → B, ∀ i ∈ T, c * g i = algebraMap B (Localization.Away s) (b i) := by
  choose n z hn using fun i => IsLocalization.Away.surj s (g i)
  let N := T.sup n
  refine ⟨_,IsLocalization.Away.algebraMap_pow_isUnit s N,fun i => z i * s^(N-n i),?_⟩
  intro i hi
  have hh : n i ≤ N := Finset.le_sup hi
  rw [map_mul,map_pow,←hn,mul_assoc,←pow_add,Nat.add_sub_of_le hh,mul_comm]

end
end CharTwo.OrbitOpen
