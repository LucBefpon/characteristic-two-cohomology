import PhaseTwo.MultiplicitySection
import CharTwo.Intersection

/-!
# Strict drop of the degree along prime specializations

Apply Artin–Rees in the original affine ring to I + (a). Cancellation
modulo I gives a single shift of the filtration controlling the kernel
of multiplication by a at every order. The difference of two shifted
Hilbert functions has one lower degree.
-/
namespace PhaseTwo.Multiplicity
open CharTwo Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
variable {m I J : Ideal R} {d n : ℕ} {a b : R}

theorem shifted_colon [IsNoetherianRing R] (m : Ideal R) (hI : I.IsPrime) (ha : a ∉ I) :
    ∃ k : ℕ, ∀ q : ℕ, (I ⊔ m^(q+k)).colon {a} ≤ I ⊔ m^q := by
  obtain ⟨k,hk⟩ := artin_rees_ideals m (I ⊔ Ideal.span {a})
  refine ⟨k,fun q x hx => ?_⟩
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (colon_mem_iff.mp hx)
  have ha' : a ∈ I ⊔ Ideal.span {a} :=
    Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have hz' : z ∈ I ⊔ Ideal.span {a} := by
    rw [show z = a*x-y by rw [← he,add_sub_cancel_left]]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ ha') (Submodule.mem_sup_left hy)
  have hm := hk (q+k) (show z ∈ m^(q+k) ⊓ (I ⊔ Ideal.span {a}) from ⟨hz,hz'⟩)
  rw [Nat.add_sub_cancel,Ideal.mul_sup] at hm
  obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hm
  obtain ⟨t,ht,rfl⟩ := Ideal.mem_mul_span_singleton.mp hv
  have hxt : a * (x-t) ∈ I := by
    rw [mul_sub,← he,← huv,← add_assoc,mul_comm t,add_sub_cancel_right]
    exact I.add_mem hy (Ideal.mul_le_right hu)
  have h' := (hI.mem_or_mem hxt).resolve_left ha
  exact Submodule.mem_sup.mpr ⟨_,h',_,ht,sub_add_cancel _ _⟩

variable [Algebra.FiniteType K R]

theorem Rational.section_drop (h : Rational K m) (hI : I.IsPrime) (hIJ : I < J)
    (hlo : Reaches (sectionLengths K m I) (d+1) 0) :
    Reaches (sectionLengths K m J) d 0 := by
  let := Algebra.FiniteType.isNoetherianRing K R
  obtain ⟨a,ha,hne⟩ := Set.not_subset.mp (show ¬ (J : Set R) ⊆ I from hIJ.not_ge)
  obtain ⟨k,hk⟩ := shifted_colon m hI hne
  obtain ⟨e,he⟩ := hlo.previous
  have he' := ((Reaches.shift_iff k).mpr he).sub he
  rw [sub_self] at he'
  apply (Reaches.shift_iff k).mp
  refine ((Numerical.shift_iff k).mpr (h.section_numerical J)).bounded he'
    (fun n => sectionLengths_nonneg K m J (n+k)) ?_
  intro q
  have hi : I ⊔ Ideal.span {a} ≤ J := sup_le hIJ.le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  apply (h.section_anti hi (q+k)).trans
  have hl : I ⊔ m^(q+k) ≤ (I ⊔ m^(q+k)).colon {a} :=
    fun _ hx => colon_mem_iff.mpr (Ideal.mul_mem_left _ _ hx)
  let := h.section_finite I (q+k)
  let hf : Module.Finite K (R ⧸ (I ⊔ m^(q+k)).colon {a}) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ K hl).toLinearMap
      (Ideal.Quotient.factor_surjective hl)
  have ht : sectionLengths K m I q ≤ colength K ((I ⊔ m^(q+k)).colon {a}) :=
    colength_anti K (hk q)
  have hu := h.section_cut I a (q+k)
  omega

end
end PhaseTwo.Multiplicity
