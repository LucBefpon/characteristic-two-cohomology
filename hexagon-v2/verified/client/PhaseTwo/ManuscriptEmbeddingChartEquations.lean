import PhaseTwo.ManuscriptEmbeddingChartKernel

/-!
# Linear equations for the lift of a projective transformation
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

variable {L M N : Submodule K E} {T : Subalgebra K E} {b : E}

variable {a : G.Point K → E}
open Module

def equations (X : G.AlgebraAction R) (b : E) (o : M) (g : G.Point K) :
    Module.End K M →ₗ[K] (M →ₗ[K] E) where
  toFun D := (LinearMap.mul K E (translate X E g b)).comp (M.subtype.comp D) -
    (LinearMap.mul K E (D o)).comp
    ((translate X E g).toLinearMap.comp ((LinearMap.mul K E b).comp M.subtype))
  map_add' D F := by
    apply LinearMap.ext
    intro x
    change translate X E g b * ((D x : E) + (F x : E)) -
      ((D o : E) + (F o : E)) * translate X E g (b*x) =
      (translate X E g b * (D x : E) - (D o : E) * translate X E g (b*x)) +
      (translate X E g b * (F x : E) - (F o : E) * translate X E g (b*x))
    ring
  map_smul' k D := by
    apply LinearMap.ext
    intro x
    change translate X E g b * (k • (D x : E)) -
      (k • (D o : E)) * translate X E g (b*x) =
      k • (translate X E g b * (D x : E) - (D o : E) * translate X E g (b*x))
    rw [mul_smul_comm,smul_mul_assoc,smul_sub]

theorem equations_apply (X : G.AlgebraAction R) (b : E) (o : M) (g : G.Point K)
    (D : Module.End K M) (x : M) :
    equations X b o g D x = translate X E g b * (D x : E) -
      (D o : E) * translate X E g (b*x) := rfl

theorem translate_regular (X : G.AlgebraAction R) {x : E} (hx : x ∈ ordinary K R E) :
    Lift.Regular (fun g => translate X E g x) := by
  obtain ⟨y,rfl⟩ := hx
  have he : (fun g => translate X E g (IsScalarTower.toAlgHom K R E y)) =
      fun g => (IsScalarTower.toAlgHom K R E).toLinearMap (X.rep.onPoints g y) := by
    funext g
    rw [X.act_rep]
    exact translate_base g y
  change Lift.Regular (fun g => translate X E g (IsScalarTower.toAlgHom K R E y))
  rw [he]
  exact (Lift.Regular.orbit _ _).map _

theorem equations_regular [Module.Finite K M] (hl : Envelope X L) (hp : Pair T L M N b)
    (o : M) (D : Module.End K M) :
    Lift.Regular (fun g => equations X b o g D) := by
  apply operator_regular
  intro x
  have hb : b ∈ ordinary K R E := hl.ordinary_mem (by
    simpa only [one_mul] using hp.products _ hp.one _ hp.mem)
  have hx : b * x ∈ ordinary K R E := hl.ordinary_mem (by
    rw [mul_comm];exact hp.products _ x.property _ hp.mem)
  exact sub_fun ((translate_regular X hb).map ((LinearMap.mul K E).flip (D x)))
    ((translate_regular X hx).map (LinearMap.mul K E (D o)))

end
end PhaseTwo.ManuscriptEmbedding.ChartModel
