import PhaseTwo.ManuscriptEmbeddingChartPath
import PhaseTwo.ManuscriptChowConnect
import PhaseTwo.DerivedCenter

/-!
# Motion along all translates of a derived-group orbit
-/
namespace PhaseTwo.ManuscriptEmbedding.ChartModel
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

open Polynomial
variable {γ : K → G.Point K}

theorem polynomial_motion (X : G.AlgebraAction R) (x : G.Point (Polynomial K))
    (hx : Point.specializeAt 0 x = 1) : Motion X E (fun t => Point.specializeAt t x) := by
  refine ⟨hx,?_⟩
  rintro _ ⟨a,rfl⟩
  let i := IsScalarTower.toAlgHom K R E
  obtain ⟨s,h⟩ := ((Lift.Regular.orbit X.rep a).map i.toLinearMap).expand
  refine ⟨∑ l ∈ s, (x.eval l.2).map (algebraMap K E) * Polynomial.C l.1,fun t => ?_⟩
  change _ = translate X E _ (algebraMap R E a)
  rw [translate_base,←X.act_rep]
  have he := h (Point.specializeAt t x)
  rw [eval_finsetSum,show algebraMap R E _ = _ from he]
  exact Finset.sum_congr rfl fun l _ => by
    rw [eval_mul,eval_C,eval_map_apply,Point.specializeAt_eval,Algebra.smul_def]

def TrivialCenter (X : G.AlgebraAction R) : Prop :=
  ∀ c ∈ Subgroup.center (G.Point K), ∀ a, X.act c a = a

theorem TrivialCenter.field (h : TrivialCenter X) {c : G.Point K}
    (hc : c ∈ Subgroup.center (G.Point K)) (x : E) : translate X E c x = x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  rw [map_div₀,translate_base,translate_base,h _ hc,h _ hc]

open _root_.PhaseTwo.ManuscriptChow _root_.PhaseTwo.Derived

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem motion_to (red : G.Reductive) (h : TrivialCenter X) (g : G.Point K) :
    ∃ γ : K → G.Point K, Motion X E γ ∧ translate X E (γ 1) = translate X E g := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let := red.domain
  let p := rank.rootGroups hd
  have le : simpleGroup p ≤ endpoints G := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,_,t,rfl|rfl⟩
    · exact end_root _ _
    exact end_root _ _
  rw [simple_eq red p] at le
  obtain ⟨a,ha,c,hc,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ _root_.commutator (G.Point K) ⊔ Subgroup.center _ from
      by rw [center_generate red];trivial)
  obtain ⟨x,hx,h1⟩ := le ha
  refine ⟨_,polynomial_motion X x (MonoidHom.mem_ker.mp hx),AlgHom.ext fun y => ?_⟩
  rw [h1,translate_mul,h.field hc]

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
