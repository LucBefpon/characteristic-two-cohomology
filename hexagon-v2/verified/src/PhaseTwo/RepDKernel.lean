import CharTwo.CentralIsogeny

/-!
# The scheme kernel of a homomorphism of affine groups
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}


abbrev isoKernel (π : L.Hom H) := B ⧸ Ideal.map π.pull H.m

theorem kernel_point_iff (π : L.Hom H) (z : L.Point R) :
    π.point z = 1 ↔ Ideal.map π.pull H.m ≤ RingHom.ker z.eval := by
  constructor
  · intro hz
    refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
    change z.eval (π.pull a) = 0
    rw [← Hom.point_eval,hz,Point.one_eval,show H.ε a = 0 from ha,map_zero]
  intro h
  apply Point.ext
  apply AlgHom.ext
  intro a
  have hm : a - algebraMap K A (H.ε a) ∈ H.m := by
    change H.ε (a - algebraMap K A (H.ε a)) = 0
    rw [map_sub,H.ε.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hh := RingHom.mem_ker.mp (h (Ideal.mem_map_of_mem π.pull hm))
  rw [map_sub,map_sub,π.pull.commutes,z.eval.commutes] at hh
  rw [Hom.point_eval,Point.one_eval]
  exact sub_eq_zero.mp hh

def kernelPoint (π : L.Hom H) (R : Type) [CommRing R] [Algebra K R] :
    (isoKernel π →ₐ[K] R) ≃ (π.point (R := R)).ker where
  toFun u := ⟨⟨u.comp (Ideal.Quotient.mkₐ K _)⟩,(kernel_point_iff π _).mpr (by
    intro b hb
    change u (Ideal.Quotient.mk _ b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero])⟩
  invFun z := Ideal.Quotient.liftₐ _ z.val.eval
    (fun _ hb => (kernel_point_iff π _).mp z.property hb)
  left_inv u := by
    apply AlgHom.ext
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  right_inv z := Subtype.ext (Point.ext (AlgHom.ext fun _ => rfl))

theorem kernelPoint_natural (π : L.Hom H) (e : R →ₐ[K] S)
    (u : isoKernel π →ₐ[K] R) :
    (kernelPoint π S (e.comp u)).val = Point.extend e (kernelPoint π R u).val := rfl

end PhaseTwo.Rep
