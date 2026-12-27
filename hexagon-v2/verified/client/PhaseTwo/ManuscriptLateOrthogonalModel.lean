import PhaseTwo.ManuscriptLateOrthogonalSquare
import PhaseTwo.ACInduction

/-! # Theorem 12.6, nonreducedness from the vector weights -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} [CharP K 2]
open CharTwo.PhaseTwo.AC

namespace Model
variable (M : Model G n)

def move : Form n A := fun a => M.mat a + vec A a

omit [CharP K 2] in
theorem move_eval (g : G.Point K) (a b : Slot n) :
    g.eval (M.move a b) = displacement (M.op g) a b := by
  simp only [move,Pi.add_apply,map_add,M.matrix,displacement,vec,Pi.single_apply,
    apply_ite g.eval,map_one,map_zero]

theorem move_one (a b : Slot n) : G.ε (M.move a b) = 0 := by
  change (1 : G.Point K).eval _ = _
  rw [M.move_eval,displacement,M.one,Pi.add_apply,CharTwo.add_self_eq_zero]

theorem vanish {w : Space n A} (hw : ∀ a, (w a)^2 = M.defectColumn a)
    (g : G.Point K) (hg : g^2 = 1) :
    g.eval (contraction (corrected M.move w)) = 0 := by
  have hi (x) : M.op g (M.op g x) = x := by rw [← M.mul,← sq,hg,M.one]
  have hq := M.shift g (g.eval ∘ w) (fun i => by rw [← hw,map_pow];rfl)
  have he (a b : Slot n) :
      g.eval (corrected M.move w a b) = corrected (displacement (M.op g)) (g.eval ∘ w) a b := by
    exact (corrected_map g.eval.toRingHom _ _ _ _).trans (by
      rw [show (fun i j => g.eval.toRingHom (M.move i j)) = displacement (M.op g)
        from funext fun i => funext fun j => M.move_eval g i j];rfl)
  exact (contraction_map g.eval.toRingHom _).trans ((congrArg contraction
    (funext fun a => funext fun b => he a b)).trans (orthogonal_zero _ _ hi (M.symplectic g) hq))

end Model

namespace VectorWeights
variable {M : Model G n} {μ : Slot n → F.P} (h : VectorWeights M d μ)
include h

omit [CharP K 2] in
theorem column_jet {x : G.lie} (hx : x ∈ subgroupLie F.T.τ.range) (a b : Slot n) :
    jet M.move x a b = if a = b then F.T.dChar (μ a) x else 0 := by
  have he : x.val.lin (vec A a b) = 0 := by
    simp only [vec,Pi.single_apply,apply_ite x.val.lin,map_zero,((mem_lie _).mp x.property).one,
      ite_self]
  unfold jet Model.move
  rw [Pi.add_apply,map_add,he,add_zero]
  by_cases hh : a = b
  · subst b
    rw [ite_eq_left rfl]
    apply (F.T.dChar_eq hx _ ?_).symm
    intro t
    rw [M.matrix,h.scale]
    simp [vec]
  rw [ite_eq_right hh,← map_zero x.val.lin]
  apply F.T.tangent_restrict hx
  intro t
  rw [M.matrix,h.scale]
  simp [vec,Ne.symm hh]

variable [Algebra.FiniteType K A] [IsAlgClosed K]

theorem nonreduced (red : G.Reductive) (p : d.RootGroups) (a b : Node d)
    {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (ha : ∀ l, Lattice.pair (μ (f l)) (d.coroot a.val) =
      (if l = i then 1 else 0) - (if l = j then 1 else 0))
    (hb : ∀ l, Lattice.pair (μ (f l)) (d.coroot b.val) =
      (if l = j then 1 else 0) - (if l = k then 1 else 0)) :
    ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  choose w hw using h.square red
  have hw' (i : Slot n) : G.ε (w i) = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← map_pow,hw,M.defect_one]
  have hd (c : Node d) (u v : Fin n)
      (he : ∀ l, Lattice.pair (μ (f l)) (d.coroot c.val) =
        (if l = u then 1 else 0) - (if l = v then 1 else 0)) :
      Diagonal (jet M.move (rootAt p c).corootTangent) u v := by
    have hc := h.column_jet (rootAt p c).coroot_mem
    refine ⟨fun a b hab => (hc a b).trans (ite_eq_right hab),fun l => ?_⟩
    rw [hc,ite_eq_left rfl,Root.coroot_pair,he,Int.cast_sub,CharTwo.sub_eq_add]
    unfold two
    split_ifs <;> simp
  exact obstruction red M.move w M.move_one hw' (M.vanish hw) F.T
    (rootAt p a).coroot_mem (rootAt p b).coroot_mem hij hjk (hd a i j ha) (hd b j k hb)

end VectorWeights
end
end PhaseTwo.ManuscriptLate.Orthogonal
