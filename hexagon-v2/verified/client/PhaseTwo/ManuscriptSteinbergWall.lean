import PhaseTwo.ManuscriptSteinbergPrincipal

/-! # A neutral root has zero pairing with the weight of the minor -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

namespace Highest
variable (V : Highest F) (S : Finset V.I)

theorem minor_torus_right (g : G.Point K) (t : TorusPoints K F.rank) :
    (g * F.T.τ t).eval (V.minor S) =
      g.eval (V.minor S) * (character (V.mass S) t : K) := by
  rw [← V.minor_torus S t]
  refine V.minor_mul S _ _ (fun _ j _ hj i hi => ?_)
  rw [V.torus,ite_eq_right (show i ≠ j from fun e => hi (e.symm ▸ hj)),mul_zero]

variable [Infinite K] {a : F.P}

theorem neutral (p : Pin d a) (hu : V.ClosedFor S a) (hl : V.ClosedFor S (-a)) :
    d.rootReflection a (V.mass S) = V.mass S := by
  have he (g : G.Point K) : (g * p.n).eval (V.minor S) = g.eval (V.minor S) := by
    rw [p.word,← mul_assoc,← mul_assoc,V.root_right S hu p.plus,
      V.root_right S hl p.minus,V.root_right S hu p.plus]
  have hn : p.n.eval (V.minor S) = 1 := by
    simpa only [one_mul,V.minor_one] using he 1
  by_contra h
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) h
  obtain ⟨s,hs,hc⟩ := p.implements t
  have h' : F.T.τ t * p.n = p.n * F.T.τ s := by
    rw [← hs,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  apply ht
  rw [hc]
  apply Units.ext
  have hx := he (F.T.τ t)
  rwa [h',V.minor_torus_right,hn,one_mul,V.minor_torus] at hx

theorem pairing_zero (p : Pin d a) (ha : a ∈ d.roots)
    (hu : V.ClosedFor S a) (hl : V.ClosedFor S (-a)) :
    Lattice.pair (V.mass S) (d.coroot a) = 0 := by
  have he := V.neutral S p hu hl
  rw [reflection_apply,sub_eq_self] at he
  have hp := congrArg (fun x => Lattice.pair x (d.coroot a)) he
  simp only [Lattice.smul_pair,(d.reflection a ha).1,zero_pair] at hp
  omega


end Highest

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
