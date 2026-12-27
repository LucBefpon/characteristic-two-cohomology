import CharTwo.VertexOrbitOpenCorrection

/-!
# Smoothness of a dense orbit as an open subscheme

Each orbit translate of a nonzero correctable multiplier is still
correctable. These translates cover G. Faithful descent gives a
cover on the represented orbit and the correction argument lifts
every affine test point through every square-zero extension.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup Local.Thickening

def Target.Smooth (P : Target K) : Prop :=
  ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (u : S →ₐ[K] T), Function.Surjective u → Small u → Function.Surjective (P.map u)

variable {G : AffineGroup K A} (X : G.AlgebraAction B) (y : B →ₐ[K] K)
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem good_cover (hi : Function.Injective (X.orbitAt y))
    {ι : Type} [Finite ι] (π : MvPolynomial ι K →ₐ[K] B) (hπ : Function.Surjective π) :
    Covers (X.orbitAt y) (project π '' (good (small π) : Set (Neighborhood π))) := by
  let := Function.Injective.isDomain _ hi
  obtain ⟨a,ha,he⟩ := good_nonzero π hπ
  obtain ⟨z,hz⟩ : ∃ z : G.Point K, z.eval (X.orbitAt y (project π a)) ≠ 0 := by
    by_contra! h
    exact he (hi (G.separating_of_reduced fun g => by rw [h,map_zero,map_zero]))
  apply covers_of_points
  intro p
  let g : G.Point K := ⟨p⟩
  let b := g * z⁻¹
  obtain ⟨s,hs⟩ := universal π (project π) (project_onto π hπ) (small π) (X.act b)
  obtain ⟨t,ht⟩ := universal π (project π) (project_onto π hπ) (small π) (X.act b⁻¹)
  have hg : s a ∈ good (small π) :=
    transport (small π) s t (X.act b) (X.act b⁻¹) hs ht (fun x => by
      rw [←AlgHom.comp_apply,←X.act_mul,mul_inv_cancel,X.act_one,AlgHom.id_apply]) ha
  refine ⟨_,⟨s a,hg,rfl⟩,?_⟩
  change G.regular (X.orbitAt y (project π (s a))) g ≠ 0
  rw [hs,X.orbitAt_act,G.regular_left,show b⁻¹*g = z by
    rw [show b = g*z⁻¹ from rfl,mul_inv_rev,inv_inv,inv_mul_cancel_right]]
  exact hz

theorem orbit_smooth [Algebra.FiniteType K B] (hi : Function.Injective (X.orbitAt y)) :
    (orbit X y).Smooth := by
  obtain ⟨ι,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K B)
  have hc := good_cover X y hi π hπ
  intro S T _ _ _ _ u hu hz x
  obtain ⟨W,_,_,l,r,hl,hr⟩ := exists_cartesian hi (orbit_cover_domain X y hi) x.property
  have hx : Covers x.val (project π '' (good (small π) : Set (Neighborhood π))) := by
    apply hl.detect
    rw [hr.square]
    exact hc.comp r
  obtain ⟨w,hw⟩ := universal π u hu hz x.val
  obtain ⟨q,hq⟩ := correct hu hz (project_onto π hπ) (small π) w x.val hw hx
  exact ⟨⟨q,detect_open hu hz (hq.symm ▸ x.property)⟩,Subtype.ext hq⟩

end
end CharTwo.OrbitOpen
