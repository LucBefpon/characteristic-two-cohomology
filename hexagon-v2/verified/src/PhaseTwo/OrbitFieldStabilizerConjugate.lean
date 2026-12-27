import PhaseTwo.OrbitFieldStabilizerPrime

/-! # Conjugacy of closed subschemes and their represented subgroups -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

def Carries (g : G.Point K) (I J : Ideal A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (x : G.Point R),
    I ≤ RingHom.ker x.eval ↔ J ≤ RingHom.ker ((base R g)⁻¹ * x * base R g).eval

variable {g : G.Point K} {I J : Ideal A}

theorem Carries.inverse (h : Carries g I J) : Carries g⁻¹ J I := by
  intro R _ _ x
  have he := (h R ((base R g⁻¹)⁻¹ * x * base R g⁻¹)).symm
  rw [base_inv,inv_inv] at he ⊢
  rwa [show (base R g)⁻¹ * (base R g * x * (base R g)⁻¹) * base R g = x by group] at he

theorem Carries.comap_le (h : Carries g I J) :
    J ≤ I.comap (conjugate g).pull := by
  let x : G.Point (A ⧸ I) := ⟨Ideal.Quotient.mkₐ K I⟩
  have hx : I ≤ RingHom.ker x.eval := fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have he := (h _ x).mp hx
  rw [← conjugate_point] at he
  intro a ha
  change (conjugate g).pull a ∈ I
  exact Ideal.Quotient.eq_zero_iff_mem.mp (he ha)

theorem Carries.equations (h : Carries g I J) :
    J = I.comap (conjugate g).pull := by
  refine le_antisymm h.comap_le ?_
  intro a ha
  have he : (conjugate g⁻¹).pull ((conjugate g).pull a) ∈ J := h.inverse.comap_le ha
  rwa [← AlgHom.comp_apply,← conjugate_mul,inv_mul_cancel,conjugate_one,AlgHom.id_apply] at he

theorem Carries.hull {H D : Subgroup (G.Point K)}
    (h : Carries g (Hull.ideal H) (Hull.ideal D)) :
    ∃ e : (Hull.scheme H).Isomorphism (Hull.scheme D),
      (Hull.incl D).comp e.hom = (conjugate g).comp (Hull.incl H) := by
  have hc : ((conjugate g).comp (Hull.incl H)).ClosedImmersion := by
    intro b
    obtain ⟨a,ha⟩ := Hull.onto H b
    refine ⟨(conjugate g⁻¹).pull a,?_⟩
    rw [Hom.comp_pull,← AlgHom.comp_apply (conjugate g).pull,
      ← conjugate_mul,mul_inv_cancel,conjugate_one,AlgHom.id_apply]
    exact ha
  have hd : (Hull.incl D).ClosedImmersion := Hull.onto D
  have hr (S : Type) [CommRing S] [Algebra K S] :
      (((conjugate g).comp (Hull.incl H)).point (R := S)).range =
        ((Hull.incl D).point (R := S)).range := by
    apply Subgroup.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      rw [Hull.points]
      change InSubgroup D ((conjugate g).point ((Hull.incl H).point x))
      rw [conjugate_point]
      exact (h S _).mp ((Hull.points H _).mp ⟨x,rfl⟩)
    intro hy
    have hx : (conjugate g⁻¹).point y ∈ ((Hull.incl H).point (R := S)).range := by
      rw [Hull.points,conjugate_point]
      exact (h.inverse S _).mp ((Hull.points D _).mp hy)
    obtain ⟨x,hx⟩ := hx
    refine ⟨x,?_⟩
    change (conjugate g).point ((Hull.incl H).point x) = y
    rw [hx,conjugate_point,conjugate_point,base_inv]
    group
  obtain ⟨u,v,he,_,hl,hr⟩ := hc.unique_of_range hd hr
  exact ⟨⟨u,v,hl,hr⟩,he⟩

end
end PhaseTwo.OrbitFieldStabilizer

