import RealizationPullback

/-! # Positive simple operators detect normalized isomorphisms

An operator on a simple module that commutes with the torus and simple
positive flows and fixes the highest vector must be the identity.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E) (P : Pins E)
variable {M : Type} [AddCommGroup M] [Module L M] (V : H.Representation M)
open Construction (Node)
variable [IsAlgClosed L]

theorem step_commutes (sep : H.separating) {a : D.P} (p : D.Parameter a)
    (u : Module.End L M) (h : ∀ t x, u (V.onPoints (p.u t) x) = V.onPoints (p.u t) (u x))
    (x : M) : u (step V p x) = step V p (u x) := by
  apply Representation.dual_ext (K := L)
  intro f
  have he : p.path.eval (V.coeff (f.comp u) x) = p.path.eval (V.coeff f (u x)) := by
    apply Polynomial.funext
    intro z
    rw [← Point.specializeAt_eval,← Point.specializeAt_eval,p.path_at,
      ← H.regular_apply,← H.regular_apply,V.regular_coeff,V.regular_coeff,
      LinearMap.comp_apply,h]
  have hh := (orbit_coeff V sep p (f.comp u) x 1).symm
  rwa [he,orbit_coeff V sep,pow_one] at hh

variable [Algebra.FiniteType L B] [IsDomain B] (g : Geometry E)
  {v : M} {a : F.P} (hv : Highest E V (e.wt a) v) (hs : SimpleAction V.onPoints)
  (u : Module.End L M) (hu : u v = v)
  (hT : ∀ t x, u (V.onPoints (D.T.τ (torusMap e t)) x) =
    V.onPoints (D.T.τ (torusMap e t)) (u x))

include g hv hs hu hT in
theorem fixes_top (x : M) : topForm e V hv (u x) = topForm e V hv x := by
  let s := E.split V
  rw [← s.sum_proj x,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := s.weight_proj b x
  have h' : u (s.proj b x) ∈ E.weights.eig V.onPoints b := by
    apply (E.eig_iff V).mpr
    intro t
    obtain ⟨t,rfl⟩ := (torusMap e).surjective t
    rw [← hT,(E.eig_iff V).mp h,map_smul]
  by_cases he : e.wt a = b
  · subst b
    by_cases hz : s.proj (e.wt a) x = 0
    · rw [hz,map_zero]
    have hw : Highest E V (e.wt a) (s.proj (e.wt a) x) := ⟨hz,h,hv.top⟩
    obtain ⟨c,hc⟩ := hv.upperLine g hs (fun _ => hw.fixed g.support.positive)
    rw [hc,map_smul,hu]
  rw [top_vanish e V hv he h',top_vanish e V hv he h]

variable [CharZero L]
include g hv hs hu hT in
theorem positive_centralizer
    (h : ∀ (j : Node d) t x, u (V.onPoints ((pinAt e P j).plus.u t) x) =
      V.onPoints ((pinAt e P j).plus.u t) (u x)) (x : M) : u x = x := by
  apply read_injective e P V hv g hs
  funext k z
  change readAt e P V hv z (u x) = readAt e P V hv z x
  induction z generalizing x with
  | nil => exact fixes_top e V g hv hs u hu hT x
  | cons j z ih =>
    rw [readAt,LinearMap.comp_apply,LinearMap.comp_apply,raising,
      ← step_commutes V g.separating _ u (h j),ih]

#print axioms positive_centralizer
end PhaseTwo.Manuscript.Forms.Comparison
