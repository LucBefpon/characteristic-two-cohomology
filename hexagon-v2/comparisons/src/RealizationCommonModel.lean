import RealizationReadingAction
import RealizationInvariant

/-! # The same explicit word space realizes every matched simple module

The kernel and the inverse image of the cyclic span are both stable
under the torus and both sets of simple differentials. Simplicity
eliminates the kernel and bounds the image. All lowering words occur.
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
open Construction (Node nodeRoot Words wt up down seed cyclic monomial diag Graded)
variable [IsAlgClosed L] {a c : F.P} {v x : M} (hv : Highest E V (e.wt a) v)
variable [CharZero L] [Algebra.FiniteType L B] [IsDomain B] (g : Geometry E)
  (hs : SimpleAction V.onPoints)
include g hs

theorem read_injective : Function.Injective (reading e P V hv) := by
  let r := reading e P V hv
  have hk : Weights.Stable V.onPoints r.ker := by
    apply stable e P V g
    · intro t x hx
      change reading e P V hv x = 0 at hx
      rw [LinearMap.mem_ker,show r = _ from rfl,read_torus,hx,map_zero]
    · intro i x hx
      change reading e P V hv x = 0 at hx
      rw [LinearMap.mem_ker,show r = _ from rfl,read_up,hx,map_zero]
    intro i x hx
    change reading e P V hv x = 0 at hx
    rw [LinearMap.mem_ker,show r = _ from rfl,read_down e P V hv g,hx,map_zero]
  apply LinearMap.ker_eq_bot.mp
  by_contra hn
  have he : reading e P V hv v = 0 := LinearMap.mem_ker.mp ((Submodule.eq_top_iff'.mp
    (hs _ hk hn)) v)
  rw [read_seed e P V hv g] at he
  exact Construction.seed_ne () he

theorem read_range : (reading e P V hv).range = cyclic d (fun _ : Unit => a) L := by
  let r := reading e P V hv
  let U := cyclic d (fun _ : Unit => a) L
  have hk : Weights.Stable V.onPoints (U.comap r) := by
    apply stable e P V g
    · intro t x hx
      rw [Submodule.mem_comap,show r = _ from rfl,read_torus]
      exact Construction.cyclic_diag _ (show reading e P V hv x ∈ U from hx)
    · intro i x hx
      rw [Submodule.mem_comap,show r = _ from rfl,read_up]
      exact Construction.cyclic_up i (show reading e P V hv x ∈ U from hx)
    intro i x hx
    rw [Submodule.mem_comap,show r = _ from rfl,read_down e P V hv g]
    exact Construction.cyclic_down i (show reading e P V hv x ∈ U from hx)
  have hv' : v ∈ U.comap r := by
    change reading e P V hv v ∈ U
    rw [read_seed e P V hv g]
    exact Construction.monomial_mem _ () []
  have he := hs _ hk ((U.comap r).ne_bot_iff.mpr ⟨v,hv',hv.nonzero⟩)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (Submodule.eq_top_iff'.mp he) x
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k,w⟩,rfl⟩
  cases k
  change monomial (fun _ : Unit => a) () w ∈ (reading e P V hv).range
  induction w with
  | nil => exact ⟨v,read_seed e P V hv g⟩
  | cons i w ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨lowering e P V i x,by rw [read_down e P V hv g,hx,monomial]⟩

def commonModel (g : Geometry E) (hs : SimpleAction V.onPoints) :
    M ≃ₗ[L] cyclic d (fun _ : Unit => a) L :=
  LinearEquiv.ofInjective (reading e P V hv) (read_injective e P V hv g hs) |>.trans
    (LinearEquiv.ofEq _ _ (read_range e P V hv g hs))

theorem model_value (x : M) : (commonModel e P V hv g hs x).val = reading e P V hv x := rfl

#print axioms read_injective
#print axioms read_range
#print axioms commonModel
end PhaseTwo.Manuscript.Forms.Comparison
