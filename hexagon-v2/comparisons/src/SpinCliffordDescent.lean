import SpinCliffordFaithful

/-!
# Effective descent of a prescribed Clifford element
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}

open CharTwo.OrbitOpen
attribute [local instance] special_finite
variable [CharP K 2] {π : G.Hom (special K n alt)}

omit [CharP K 2] in
theorem matrix_faithful {u : R →ₐ[K] S} (hu : Fppf u.toRingHom)
    {M N : Mat n R} (he : M.map u = N.map u) : M = N :=
  Matrix.ext fun i j => hu.injective (congrArg (fun a : Mat n S => a i j) he)

namespace Model
variable (m : Model π)

/-- Gluing uses injectivity on the double overlap, including its nilpotents. -/
theorem glue (h : ∀ (T : Type) [CommRing T] [Algebra K T], Function.Injective (m.rep T))
    {u : R →ₐ[K] S} (hu : Fppf u.toRingHom)
    {P : Mat n R} (z : G.Point S) (hz : m.rep S z = P.map u) : ∃ x : G.Point R, m.rep R x = P := by
  have hp : Compatible u z.eval := by
    intro T _ _ v w he
    have hx : Point.extend v z = Point.extend w z := by
      apply h T
      rw [m.natural,m.natural,hz]
      exact congrArg (fun a : R →ₐ[K] T => P.map a) he
    exact congrArg Point.eval hx
  obtain ⟨f,hf,_⟩ := hu.descend z.eval hp
  have e : Point.extend u (⟨f⟩ : G.Point R) = z := Point.ext hf
  refine ⟨⟨f⟩,matrix_faithful hu ?_⟩
  rw [← m.natural,e,hz]

variable [IsAlgClosed K] [Algebra.FiniteType K A] (a : Axis π) (hπ : CentralIsogeny π)
  (hn : 0 < n) (hs : (special K n alt).Smooth) (hf : Full K n alt)
include a hπ hn hs hf

theorem realizes_range (P : Mat n R) (y : (special K n alt).Point R)
    (h : Realizes P (toMatrix y)) : ∃ x : G.Point R, m.rep R x = P := by
  obtain ⟨S,_,_,u,f,hu,hc⟩ := Rep.fppf_square (Rep.isogeny_fppf hπ) y.eval
  let z : G.Point S := ⟨f⟩
  have he : π.point z = Point.extend u y := Point.ext hc.square.symm
  have hm := m.realizes z
  rw [he,toMatrix_extend] at hm
  obtain ⟨r,hr,hd⟩ := hm.difference (h.map u.toRingHom)
    (by rw [← toMatrix_extend]; exact (special_test _).1)
  refine m.glue (fun _ _ _ => m.injective a hπ hn hs hf) hu (a.point r hr * z) ?_
  rw [map_mul,m.on_axis a hπ hn hs hf hr,smul_mul_assoc,one_mul]
  exact hd.symm

theorem spin_surjective (red : G.Reductive) : Function.Surjective (m.hom red (R := R)) := by
  intro z
  rcases subsingleton_or_nontrivial R with h|h
  · exact ⟨1,coord_injective (Subsingleton.elim _ _)⟩
  let := charP_of_injective_algebraMap (algebraMap K R).injective 2
  obtain ⟨g,hg,_⟩ := vector_exists z
  obtain ⟨y,rfl⟩ := realizes_special hg ((pair_criterion _).mp (coord_mem z)) hs hf
  obtain ⟨x,hx⟩ := m.realizes_range a hπ hn hs hf _ y hg
  exact ⟨x,coord_injective ((m.coord_hom red x).trans hx)⟩

theorem spin_bijective (red : G.Reductive) : Function.Bijective (m.hom red (R := R)) := by
  refine ⟨fun x y e => m.injective a hπ hn hs hf ?_,m.spin_surjective a hπ hn hs hf red⟩
  rw [← m.coord_hom red,← m.coord_hom red,e]

#print axioms spin_bijective
end Model

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
