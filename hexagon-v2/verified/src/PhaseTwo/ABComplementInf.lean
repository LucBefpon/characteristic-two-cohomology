import PhaseTwo.ABComplementEquivalence
import PhaseTwo.RepDTorus

/-! # The image of a reductive Levi and the infinitesimal centralizer -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w : G.Point R}
open PhaseTwo.Rep


theorem fixed_image (redL : L.Reductive) (hc : ι.ClosedImmersion)
    (he : (ι.point (R := K)).range = T.central ⊤)
    (hw : w ∈ (ι.point (R := R)).range) : TorusCommutes T w := by
  let := hc.finite_type
  obtain ⟨p,rfl⟩ := hw
  intro t
  have h : ((conjugate (T.τ t)).comp ι).pull = ι.pull := by
    apply AlgHom.ext
    intro a
    apply L.separating_of_smooth redL.smooth
    intro x
    have hm : ι.point x ∈ T.central ⊤ := he ▸ (show ι.point x ∈ ι.point.range from ⟨x,rfl⟩)
    have htx := Subgroup.mem_centralizer_iff.mp (T.central_commutes _ hm) _ ⟨t,rfl⟩
    exact congrArg (fun g => g.eval a) ((conjugate_eq_iff _ _).mpr htx)
  have e : (conjugate (T.τ t)).point (ι.point p) = ι.point p :=
    Point.ext (congrArg (p.eval.comp ·) h)
  rw [conjugate_point,mul_assoc,inv_mul_eq_iff_eq_mul] at e
  exact e

/-- Reduction to the identity over a square-zero ideal. The displacement
can have coefficients in an arbitrary K-vector space. -/
theorem infinitesimal (red : G.Reductive) (hc : ι.ClosedImmersion)
    (he : (ι.point (R := K)).range = T.central ⊤) (h : TorusCommutes T w)
    {z : R →ₐ[K] S} (hn : (RingHom.ker z)^2 = ⊥) (hw : Point.extend z w = 1) :
    w ∈ ι.point.range := by
  apply (hc.points w).mpr
  intro a ha
  change w.eval a = 0
  by_contra hz
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero K hz
  let u := Dual.ofLin G (l.comp (displacement w))
  have hu : u ∈ G.lie := by
    intro b c
    change l (displacement w (b*c)) = G.ε b * l (displacement w c) + G.ε c * l (displacement w b)
    rw [displacement_mul hn hw,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  let v : G.lie := ⟨u,hu⟩
  have hv : T.Weight 0 v := by
    intro t
    rw [Lattice.character_zero,Units.val_one,one_smul]
    apply Subtype.ext
    apply Dual.ext
    intro b
    let g := conjugate (T.τ t)⁻¹
    change l (w.eval (g.pull b) - (1 : G.Point R).eval (g.pull b)) =
      l (w.eval b - (1 : G.Point R).eval b)
    rw [← Hom.point_eval,← Hom.point_eval,map_one,show g.point w = w from h.conjugates t]
  have hm : v ∈ subgroupLie (ι.point (R := K)).range := by
    rw [he]
    have hcl : G.Closed ((⊤ : Subgroup (G.Point K)) : Set (G.Point K)) :=
      fun _ h => (h (Subgroup.mem_top _)).elim
    apply (T.central_lie hcl (red.connected K) le_top).mpr
    refine ⟨?_,hv⟩
    intro b hb
    have h0 : b = 0 := G.separating_of_smooth red.smooth fun g => by
      rw [hb g (Subgroup.mem_top _),map_zero]
    rw [h0,map_zero]
  have ha' : a ∈ Hull.ideal (ι.point (R := K)).range := by
    rintro _ ⟨p,rfl⟩
    rw [Hom.point_eval,show ι.pull a = 0 from ha,map_zero]
  have h0 := hm a ha'
  change l (w.eval a - (1 : G.Point R).eval a) = 0 at h0
  rw [InSubgroup.one (ι.point (R := K)).range R a ha',sub_zero] at h0
  exact hl h0

end
end PhaseTwo.ABComplement
