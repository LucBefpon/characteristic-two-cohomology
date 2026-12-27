import PhaseTwo.TraceGallery
import PhaseTwo.TraceStable
import CharTwo.SymbolIndexFlags

/-!
# Normalization of the splitting element

Every factor of a nonzero upper-invariant function is upper-invariant,
as can be seen on the polynomial root lines. A factor of weight zero on
the reduced orbit cover is then scalar by Borel density.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier CharTwo.Lattice
open CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag}
    {d : F.Data} {p : d.RootGroups} {a b : A} {j : R →ₐ[K] A}
    {X : G.AlgebraAction R} {C : R →+ R}

omit [CharP K 2] in
theorem upper_factor [IsDomain A] (p : d.RootGroups) (sep : G.separating)
    (hu : Upper F (a*b)) (hne : a*b ≠ 0) : Upper F b := by
  have hroot (α : F.P) (hα : α ∈ d.roots) (t : K) :
      G.regularR ((p.root α hα).plus.u t) b = b := by
    let q := (p.root α hα).plus
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hne
    rw [mul_zero]
    apply sep
    intro g
    rw [map_mul,map_zero]
    by_cases hz : g.eval (a*b) = 0
    · rw [hz,zero_mul]
    let f := q.path.eval (G.regularL g⁻¹ b)
    have he (u : K) : f.eval u = g.eval (G.regularR (q.u u) b) := by
      rw [show f = _ from rfl,← Point.specializeAt_eval,q.path_at,← G.regular_apply,
        G.regular_left,inv_inv,← G.regular_right]
      rfl
    have hn (u : K) : f.eval u ≠ 0 := by
      intro h
      apply hz
      rw [← hu _ ((p.root α hα).positive u)]
      change g.eval (G.rightPull (q.u u) (a*b)) = 0
      rw [map_mul,map_mul]
      rw [he] at h
      exact (congrArg (g.eval (G.rightPull (q.u u) a) * ·) h).trans (mul_zero _)
    have hc := no_zero_constant hn t 0
    rw [he,he,q.zero,map_one,one_apply_eq_self] at hc
    rw [map_sub,hc,sub_self,mul_zero]
  intro u h
  have hcl := p.upper h
  clear h
  induction hcl using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨α,hα,t,rfl⟩ := h
    exact hroot α hα t
  | one => rw [map_one,one_apply_eq_self]
  | mul u w _ _ ih ik => rw [map_mul,mul_apply_eq_comp,ik,ih]

variable [Algebra.FiniteType K A]

theorem fixed_scalar (red : G.Reductive) (hf : LeftFixed p.n a)
    (hu : Upper F a) (ht : Eigen F 0 a) : a = algebraMap K A (G.ε a) := by
  apply sub_eq_zero.mp
  apply DefectGood.left_detect red p
  · intro g hg
    rw [map_sub,hf g hg,G.regularL_apply,AlgHom.commutes]
  intro g hg
  rw [(d.halves red).1] at hg
  obtain ⟨_,⟨t,rfl⟩,u,hu',rfl⟩ := F.T.half_mem.mp hg
  have hu₁ : u ∈ F.U := by rw [(d.radicals red).1]; exact hu'
  have he : G.regularR (F.T.τ t * u) a = a := by
    rw [map_mul,mul_apply_eq_comp,hu _ hu₁,ht,character_zero,Units.val_one,one_smul]
  have h := congrArg (fun x => G.regular x 1) he
  rw [G.regular_right,one_mul,G.regular_one,G.regular_apply] at h
  rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,h,sub_self]

theorem Chart.normalize (e : Chart p X j) (red : G.Reductive) (hs : p.RootSpaces)
    (hnod : d.NoDouble) (hrank : d.RootRank) (hex : d.Expansion)
    (hw : d.InvolutiveLongest) (himp : F.Implements p.n d.w₀.toLinearMap)
    (h : Generator C) (hc : ∀ (g : G.Point K) x, X.act g (C x) = C (X.act g x))
    {z : R} (ht : Eigen F 0 (j z)) (hu : Upper F (borel p (j z))) (hn : borel p (j z) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ C z = algebraMap K R c := by
  let := red.domain
  let := G.coordinate_char
  obtain ⟨u,hu'⟩ := h.onto
  have he := e.decompose red hs hnod hrank hex hw himp h hc hu' z
  rw [he,pow_two,← mul_assoc] at hu hn
  have hup := upper_factor p (G.separating_of_smooth red.smooth) hu hn
  have heig : Eigen F 0 (j (C z)) := by
    intro t
    have hz : X.act (F.T.τ t) z = z := by
      apply e.inj
      rw [e.act,ht,character_zero,Units.val_one,one_smul]
    rw [← e.act,hc,hz,character_zero,Units.val_one,one_smul]
  have hs' := fixed_scalar red (e.fixed (C z)) hup heig
  refine ⟨_,fun h0 => ?_,e.inj (hs'.trans (AlgHom.commutes j _).symm)⟩
  rw [h0,map_zero] at hs'
  exact hn (by rw [hs',mul_zero])

end
end PhaseTwo.Trace
