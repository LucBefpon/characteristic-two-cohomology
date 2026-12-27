import PhaseTwo.SpanWhole
import PhaseTwo.OrbitTangent
import PhaseTwo.RepDensity
import CharTwo.VertexOrbitRankTangent

/-! # Orbit spans, embedded equations and the scaling lines -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank


def orbitSpan (x : G.lie) : Submodule K G.lie :=
  Submodule.span K (Set.range fun g : G.Point K => localAd g x)

def groupTangent (n : G.Point K) : Submodule K G.lie :=
  atIdentity (Set.range fun g => g*n*g⁻¹)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_le {x : G.lie} {W : Submodule K G.lie} :
    orbitSpan x ≤ W ↔ ∀ g : G.Point K, localAd g x ∈ W :=
  Submodule.span_le.trans Set.range_subset_iff

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_mem (x : G.lie) : x ∈ orbitSpan x := by
  simpa only [localAd_one] using orbit_le.mp (le_refl (orbitSpan x)) 1

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_stable (x : G.lie) : Stable G (orbitSpan x) := by
  intro g
  apply_rules [show orbitSpan x ≤ (orbitSpan x).comap (localAd g) from orbit_le.mpr ?_]
  intro h
  change localAd g (localAd h x) ∈ orbitSpan x
  rw [← localAd_mul]
  exact Submodule.subset_span ⟨_,rfl⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_group_stable (n : G.Point K) : Stable G (groupTangent n) := by
  apply identity_stable
  rintro g _ ⟨h,rfl⟩
  exact ⟨g*h,by group⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_tangent_le {n : G.Point K} (hn : n^2 = 1) :
    groupTangent n ≤ involutionTangent G := by
  intro v hv f hf
  apply hv
  rintro _ ⟨g,rfl⟩
  apply hf
  change (MulAut.conj g n)^2 = 1
  rw [← map_pow,hn,map_one]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem orbit_test {x v : G.lie}
    (h : ∀ f : Module.Dual K G.lie, (∀ g : G.Point K, f (localAd g x) = 0) → f v = 0) :
    v ∈ orbitSpan x := by
  let W := orbitSpan x
  let e := Module.Free.chooseBasis K (G.lie ⧸ W)
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply e.ext_elem
  intro i
  rw [map_zero]
  refine h ((e.coord i).comp W.mkQ) ?_
  intro g
  rw [LinearMap.comp_apply,Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr
    (orbit_le.mp (le_refl W) g),map_zero]

def groupRestrict (red : G.Reductive) (x : Null G) : A →ₐ[K] GroupCoord red x :=
  (groupRes red x).comp (Inversion.restrict G.σ)

def lieRestrict (x : Null G) : G.Q →ₐ[K] Coord x.property :=
  (quotient x.property).comp G.polyD.restrict

theorem group_surj (red : G.Reductive) (x : Null G) :
    Function.Surjective (groupRestrict red x) :=
  (Ideal.Quotient.mkₐ_surjective K (groupIdeal red x)).comp
    (Inversion.restrict_surjective G.σ)

omit [IsAlgClosed K] in
theorem lie_surj (x : Null G) : Function.Surjective (lieRestrict x) :=
  (quotient_surjective x.property).comp G.polyD.restrict_surjective

theorem group_zero (red : G.Reductive) (x : Null G) (f : A) :
    groupRestrict red x f = 0 ↔
    ∀ g : G.Point K, (g * (expPoint red x).val * g⁻¹).eval f = 0 := by
  rw [groupRestrict,AlgHom.comp_apply,groupRes_zero]
  constructor
  · intro h g
    have h' := congrArg g.eval h
    rw [groupPull_apply,atE,involutionEval_restrict,tr,expPoint_equivariant,map_zero] at h'
    exact h'
  intro h
  apply G.separating_of_smooth red.smooth
  intro g
  rw [groupPull_apply,atE,involutionEval_restrict,tr,expPoint_equivariant,h,map_zero]

theorem lie_zero (red : G.Reductive) (x : Null G) (p : G.Q) :
    lieRestrict x p = 0 ↔
    ∀ g : G.Point K, G.model.atVector (localAd g x.val) p = 0 := by
  rw [lieRestrict,AlgHom.comp_apply,quotient_zero]
  change G.polyD.restrict p ∈ coneIdeal x ↔ _
  rw [coneIdeal_mem red]
  constructor
  · intro h g
    have h' := congrArg g.eval h
    rw [pull_apply,coneEval_poly,map_zero] at h'
    exact h'
  intro h
  apply G.separating_of_smooth red.smooth
  intro g
  rw [pull_apply,coneEval_poly,map_zero]
  exact h g

omit [CharP K 2] in
theorem eq_zero_of_nonzero_eval {q : K[X]} (h : ∀ t : K, t ≠ 0 → q.eval t = 0) :
    q = 0 := by
  have hz : q * X = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_X,eval_zero]
    by_cases ht : t = 0
    · rw [ht,mul_zero]
    rw [h t ht,zero_mul]
  exact (mul_eq_zero.mp hz).resolve_right X_ne_zero

theorem group_path_zero (red : G.Reductive) (x : Null G) {f : A}
    (hf : groupRestrict red x f = 0) : path red x f = 0 := by
  apply eq_zero_of_nonzero_eval
  intro t ht
  obtain ⟨g,hg⟩ := PhaseTwo.Rep.scalable red x.property (Units.mk0 t ht)
  have he : scale x t = tr x g := Subtype.ext hg.symm
  rw [path_eval,line,he,tr,expPoint_equivariant]
  exact (group_zero red x f).mp hf g

theorem lower (red : G.Reductive) (x : Null G) :
    orbitSpan x.val ≤ groupTangent (expPoint red x).val := by
  apply orbit_le.mpr
  intro g
  apply orbit_group_stable
  intro f hf
  have hz := group_path_zero red x ((group_zero red x f).mpr fun y => hf _ ⟨y,rfl⟩)
  rw [← path_linear red x,hz,coeff_zero]

end
end PhaseTwo.Span
