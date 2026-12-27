import PhaseTwo.ManuscriptEarlyElevenFrame

/-! # Reflection transport preserves rank-one Gauss data -/

namespace PhaseTwo.Manuscript.Parabolic
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Extension2C.ParabolicSubalgebra CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P}

open CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity
open CharTwo.Extension2C.ParabolicNonzeroWeights

omit [Algebra.FiniteType K A] in
theorem coroot_conj (ha : a ∈ d.roots) (hb : b ∈ d.roots)
    (h : d.rootReflection a b ∈ d.roots) (r : d.Root a) (z : Kˣ) :
    r.n * F.T.τ (cocharacter (d.coroot b) z) * r.n =
      F.T.τ (cocharacter (d.coroot (d.rootReflection a b)) z) := by
  obtain ⟨u, hu, hch⟩ := r.implements (cocharacter (d.coroot b) z)
  rw [r.inv] at hu
  rw [hu]
  congr 1
  have hmet := d.metric_invariant ha b b
  have hpos := d.metric_pos ((d.positive b).mp hb).1
  have hpair (x : F.P) : character x u = character x (cocharacter (d.coroot (d.rootReflection a b)) z) := by
    rw [← hch x, character_pair, character_pair]
    congr 1
    have h₁ := d.metric_pair hb (d.rootReflection a x)
    have h₂ := d.metric_pair h x
    have h₃ := d.metric_invariant ha (d.rootReflection a x) b
    rw [show d.rootReflection a (d.rootReflection a x) = x from
      DFunLike.congr_fun (d.reflection_involution a ha) x] at h₃
    rw [← h₃] at h₁
    rw [hmet] at h₂
    nlinarith
  funext j
  simpa only [character_unit] using hpair (unitVector j)

theorem transport [IsDomain A] (rank : d.RootRank) (hd : d.NoDouble)
    (ha : a ∈ d.roots) (hb : b ∈ d.roots) (hc : c ∈ d.roots)
    (r : d.Root a) (s : d.Root b) (he : d.rootReflection a b = c) :
    ∃ t : d.Root c, vectors t = move r.n (vectors s) := by
  subst c
  let g := d.rootReflection a b
  let u : F.Parameter g :=
    Parameter.conjBy s.plus r.n _ r.implements (Root.n_sq r) rfl
  let v : F.Parameter (-g) :=
    Parameter.conjBy s.minus r.n _ r.implements (Root.n_sq r) (map_neg _ b)
  let q := rank.choices hd _ hc
  obtain ⟨x,hx⟩ := Parameter.unique_up_to_scale rank.support hd rank (positive_signed hc)
    u q.plus (q.plus_vector rank.support hd hc)
  obtain ⟨y,hy⟩ := Parameter.unique_up_to_scale rank.support hd rank (negative_signed hc)
    v q.minus (q.minus_vector rank.support hd hc)
  refine ⟨⟨u,v,fun t => by rw [hx];exact q.positive _,fun t => by rw [hy];exact q.negative _,
    r.n * s.n * r.n,fun z => ?_⟩,?_⟩
  · have h := congrArg (MulAut.conj r.n) (s.gauss z)
    rw [map_mul,map_mul,map_mul] at h
    simp only [MulAut.conj_apply,r.inv,coroot_conj ha hb hc r z] at h
    exact h
  · exact Prod.ext (conjugated_vector r.implements (Root.n_sq r) s.plus rfl)
      (conjugated_vector r.implements (Root.n_sq r) s.minus (map_neg _ b))

end
end PhaseTwo.Manuscript.Parabolic
