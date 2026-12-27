import RealizationReading

/-! # Lowering and the full torus agree with the word formulas -/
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

theorem read_coroot (i : Node d) (x : M) :
    reading e P V hv (corootOp e V i x) =
      Construction.toral (fun _ : Unit => a) (d.coroot i.val) (reading e P V hv x) := by
  let s := E.split V
  rw [← s.sum_proj x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨c,rfl⟩ := e.wt.surjective b
  have hx := s.weight_proj (e.wt c) x
  rw [on_weight e V i c hx,map_smul,(read_graded e P V hv hx).toral]

def diagonal (d : F.Data) (a : F.P) (t : TorusPoints L F.rank) : Module.End L (Words d Unit L) :=
  diag (fun _ : Unit => a) (fun c => (character c t : L))

theorem read_torus (t : TorusPoints L F.rank) (x : M) :
    reading e P V hv (V.onPoints (D.T.τ (torusMap e t)) x) =
      diagonal d a t (reading e P V hv x) := by
  let s := E.split V
  rw [← s.sum_proj x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨c,rfl⟩ := e.wt.surjective b
  have hx := s.weight_proj (e.wt c) x
  rw [(E.eig_iff V).mp hx (torusMap e t),transported_char,map_smul]
  exact (read_graded e P V hv hx (fun b => (character b t : L))).symm

variable [CharZero L] (g : Geometry E)
include g

theorem read_down (i : Node d) (x : M) :
    reading e P V hv (lowering e P V i x) =
      down (fun _ : Unit => a) i (reading e P V hv x) := by
  funext k w
  induction w generalizing x with
  | nil =>
    rw [Construction.down_nil]
    exact top_lower e P V hv g i x
  | cons j w ih =>
    have he : raising e P V j (lowering e P V i x) =
        lowering e P V i (raising e P V j x) +
          (if j = i then corootOp e V j else 0) x := by
      have hh := LinearMap.congr_fun (mixed e P V g j i) x
      rw [Construction.br_apply] at hh
      exact sub_eq_iff_eq_add'.mp hh
    change reading e P V hv (raising e P V j (lowering e P V i x)) k w =
      down (fun _ : Unit => a) i (reading e P V hv x) k (j::w)
    rw [Construction.down_cons,he,map_add,Pi.add_apply,Pi.add_apply,ih,read_up]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,read_coroot]
    rw [ite_eq_right h,ite_eq_right h,LinearMap.zero_apply,map_zero]
    rfl

#print axioms read_torus
#print axioms read_down
end PhaseTwo.Manuscript.Forms.Comparison
