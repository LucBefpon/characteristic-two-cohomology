import CharTwo.LocalSmoothDenominators

/-!
# The first infinitesimal neighborhood of a finite presentation

Every lifting problem with square-zero kernel admits a solution
after precomposition with the projection from the neighborhood.
The correction ideal for this projection meets the generic point.
-/
namespace CharTwo.Local.Thickening
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable {K R S A ι : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]
    (π : MvPolynomial ι K →ₐ[K] A)

abbrev relations := (RingHom.ker π)^2
abbrev Neighborhood := MvPolynomial ι K ⧸ relations π
abbrev quotient : MvPolynomial ι K →ₐ[K] Neighborhood π := Ideal.Quotient.mkₐ K (relations π)

theorem quotient_onto : Function.Surjective (quotient π) := Ideal.Quotient.mkₐ_surjective _ _

def project : Neighborhood π →ₐ[K] A :=
  Ideal.Quotient.liftₐ (relations π) π (fun _ hx =>
    (Ideal.pow_le_self (I := RingHom.ker π) (by decide : 2 ≠ 0)) hx)

theorem project_apply (x : MvPolynomial ι K) : project π (quotient π x) = π x := rfl

theorem project_onto (hπ : Function.Surjective π) : Function.Surjective (project π) := by
  intro a
  obtain ⟨x,rfl⟩ := hπ a
  exact ⟨quotient π x,rfl⟩

theorem small : Small (project π) := by
  intro x y
  obtain ⟨x,rfl⟩ := quotient_onto π x
  obtain ⟨y,rfl⟩ := quotient_onto π y
  intro hx hy
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [relations,pow_two]
  exact Ideal.mul_mem_mul hx hy

theorem descend {p : R →ₐ[K] S} (hz : Small p) (g : MvPolynomial ι K →ₐ[K] R)
    (f : A →ₐ[K] S) (he : ∀ x, p (g x) = f (π x)) :
    ∃ t : Neighborhood π →ₐ[K] R, (∀ x, t (quotient π x) = g x) ∧
      ∀ x, p (t x) = f (project π x) := by
  have h : relations π ≤ RingHom.ker g := by
    rw [relations,pow_two,Ideal.mul_le]
    intro x hx y hy
    rw [RingHom.mem_ker,map_mul]
    apply hz
    · rw [he,RingHom.mem_ker.mp hx,map_zero]
    · rw [he,RingHom.mem_ker.mp hy,map_zero]
  refine ⟨Ideal.Quotient.liftₐ (relations π) g (fun _ hx => h hx),fun _ => rfl,?_⟩
  intro x
  obtain ⟨x,rfl⟩ := quotient_onto π x
  exact he x

theorem universal (p : R →ₐ[K] S) (hp : Function.Surjective p) (hz : Small p)
    (f : A →ₐ[K] S) : ∃ g : Neighborhood π →ₐ[K] R, ∀ x, p (g x) = f (project π x) := by
  choose r hr using hp
  let g : MvPolynomial ι K →ₐ[K] R := aeval (fun i => r (f (π (X i))))
  have he : p.comp g = f.comp π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,show g = _ from rfl,aeval_X,hr]
  obtain ⟨t,_,ht⟩ := descend π hz g f (fun x => DFunLike.congr_fun he x)
  exact ⟨t,ht⟩

theorem good_nonzero [Finite ι] [CharP K 2] [IsAlgClosed K] [IsDomain A]
    (hπ : Function.Surjective π) : ∃ r ∈ good (small π), project π r ≠ 0 := by
  obtain ⟨w,hw⟩ := generic_section (project π) (project_onto π hπ) (small π)
  obtain ⟨u,g,hg,hg'⟩ := interpolate (small π) (quotient π) w hw
  obtain ⟨t,ht,ht'⟩ := descend π (small π) g (AlgHom.id K A) hg
  refine improve (small π) u t ht' ?_
  intro x hx
  obtain ⟨x,rfl⟩ := quotient_onto π x
  rw [ht,hg',hx,map_zero,map_mul,map_sub,map_one]
  ring

theorem section_of_good {p : R →ₐ[K] A} (hp : Function.Surjective p) (hz : Small p)
    (h : (1 : R) ∈ good hz) : ∃ s : A →ₐ[K] R, ∀ x, p (s x) = x := by
  obtain ⟨g,hg,he⟩ := h
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro x hx
    change g x = 0
    rw [he _ hx,sub_self,zero_mul]
  refine ⟨p.liftOfSurjective hp g hk,?_⟩
  intro x
  obtain ⟨x,rfl⟩ := hp x
  rw [AlgHom.liftOfSurjective_apply,hg]

end
end CharTwo.Local.Thickening
