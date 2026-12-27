import PhaseTwo.ResidualFinite
import CharTwo.CentralFlags

/-!
# Reductivity and the geometric point groups

A connected, reduced affine group is reductive if its abstract group of
geometric points is isomorphic to that of a reductive group. We also use
the variant for subgroups that generate with the center. The proof uses
the rational unipotent radical and the specialization theorem.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

open CharTwo.OrbitOpen
variable [CharP K 2] [IsAlgClosed K] {L : AffineGroup K B} {π : G.Hom L}
    {f : B →ₐ[K] A}

def NoUnipotent (G : AffineGroup K A) : Prop :=
  ∀ H : Subgroup (G.Point K), H.Normal → G.Unipotent H → H = ⊥

theorem no_unipotent [Algebra.FiniteType K A] (red : G.Reductive) : NoUnipotent G := by
  intro H hn hu
  have h : Hull.RationalRadical G := red.radical K
  have hc := h.central (red.connected K) hn hu
  obtain ⟨F⟩ := flag_existence K G red
  have ht := hc.trans (center_le_torus red F.T F.maximal)
  exact (Subgroup.eq_bot_iff_forall H).mpr fun g hg => F.T.no_unipotent (ht hg) (hu g hg)

theorem reductive [IsDomain A] [Algebra.FiniteType K A] (h : NoUnipotent G) : G.Reductive := by
  have hr : Hull.RationalRadical G := fun H hn _ _ hu => h H hn hu
  have hc := G.separating_of_reduced.geometric
  exact ⟨G.smooth_of_domain,hc,hr.geometric (hc K)⟩

omit [IsAlgClosed K] [CharP K 2] in
theorem no_unipotent_of_subgroup (h : NoUnipotent G) (u : L.Point K →* G.Point K)
    (hi : Function.Injective u)
    (hg : ∀ g, ∃ x, ∃ z ∈ Subgroup.center (G.Point K), g = u x * z) :
    NoUnipotent L := by
  intro S hn hu
  have hm : (S.map u).Normal := by
    constructor
    rintro _ ⟨y,hy,rfl⟩ g
    obtain ⟨x,z,hz,rfl⟩ := hg g
    refine ⟨x*y*x⁻¹,hn.conj_mem y hy x,?_⟩
    rw [map_mul,map_inv,map_mul,mul_inv_rev,mul_assoc (u x) z,
      ← Subgroup.mem_center_iff.mp hz (u y)]
    group
  have he := h _ hm (by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨n,hn⟩ := hu _ hy
    exact ⟨n,by rw [← map_pow,hn,map_one]⟩)
  apply (Subgroup.eq_bot_iff_forall S).mpr
  intro y hy
  apply hi
  rw [map_one]
  exact (Subgroup.eq_bot_iff_forall _).mp he _ ⟨y,hy,rfl⟩

omit [IsAlgClosed K] [CharP K 2] in
theorem no_unipotent_of_bijective (h : NoUnipotent G) (u : G.Point K →* L.Point K)
    (hu : Function.Bijective u) : NoUnipotent L := by
  let e := MulEquiv.ofBijective u hu
  exact no_unipotent_of_subgroup h e.symm.toMonoidHom e.symm.injective
    fun g => ⟨e g,1,Subgroup.one_mem _,by rw [mul_one]; exact (e.symm_apply_apply g).symm⟩

omit [IsAlgClosed K] in
theorem source_domain (h : G.separating) [IsDomain B] (hi : Function.Injective f)
    (hs : Local.Squares f.toRingHom) : IsDomain A := by
  let := G.ε.toRingHom.domain_nontrivial
  let : CharP A 2 := charP_of_injective_algebraMap (algebraMap K A).injective 2
  let e := AlgEquiv.ofInjective f hi
  let g := e.symm.toRingHom.comp ((frobenius A 2).codRestrict f.range (fun a => hs a))
  have he (a) : f (g a) = a ^ 2 := congrArg Subtype.val (e.apply_symm_apply _)
  apply Function.Injective.isDomain g
  intro a b hab
  apply h
  intro x
  apply frobenius_inj K 2
  change (x.eval a)^2 = (x.eval b)^2
  rw [← map_pow,← map_pow,← he,← he,hab]

end
end PhaseTwo.Residual
