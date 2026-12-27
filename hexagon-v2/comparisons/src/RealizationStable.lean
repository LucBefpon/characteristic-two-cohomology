import RealizationBrackets
import RealizationLift

/-! # Stability of the bracket span under the generated matrix group -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M] {S : Operators d L M}
  {a : F.P} {X Y : Module.End L M} {R P : Node d → Module.End L M}

theorem Shift.cartan_action (h : S.Shift a X) {U : Submodule L (Module.End L M)}
    (hx : X ∈ U) (hy : Y ∈ S.cartan) : br Y X ∈ U := by
  rw [br_skew]
  apply U.neg_mem
  induction hy using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨z,rfl⟩ := he
    rw [br_skew,h.toral]
    exact U.neg_mem (U.smul_mem _ hx)
  | zero => rw [map_zero];exact U.zero_mem
  | add _ _ _ _ h g => rw [map_add];exact U.add_mem h g
  | smul c _ _ h => rw [map_smul];exact U.smul_mem _ h

theorem cartan_strict (h : ∀ i, ∃ a, S.Shift a (R i)) (i : Node d) (hy : Y ∈ S.cartan) :
    br (R i) Y ∈ strict R := by
  obtain ⟨_,hi⟩ := h i
  rw [br_skew]
  exact Submodule.neg_mem _ (hi.cartan_action (Nest.letter i).mem hy)

theorem cross_action (h : ∀ i, ∃ a, S.Shift a (R i)) (h' : ∀ a Y, Nest R a Y → ∃ b, S.Shift b Y)
    (hc : ∀ i j, br (P i) (R j) ∈ S.cartan) (i : Node d) (hy : Y ∈ strict R) :
    br (P i) Y ∈ S.cartan ⊔ strict R := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h g => rw [map_add];exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [map_smul];exact Submodule.smul_mem _ c h
  | mem _ hY =>
    obtain ⟨a,hY⟩ := hY
    induction hY with
    | letter j => exact Submodule.mem_sup_left (hc i j)
    | @more j a Y hm ih =>
      have eq : br (P i) (br (R j) Y) =
          br (br (P i) (R j)) Y + br (R j) (br (P i) Y) := by
        rw [← br_br,br_apply (br (P i)),sub_add_cancel]
      rw [eq]
      obtain ⟨_,hs⟩ := h' _ _ hm
      refine Submodule.mem_sup_right (Submodule.add_mem _ (hs.cartan_action hm.mem (hc i j)) ?_)
      obtain ⟨c,hc,u,hu,e⟩ := Submodule.mem_sup.mp ih
      rw [← e,map_add]
      exact Submodule.add_mem _ (cartan_strict h j hc) (strict_closed j hu)

variable (S)

theorem cross_mem (i j : Node d) : br (S.rise i) (S.fall j) ∈ S.cartan := by
  rw [S.cross]
  split
  · exact S.H_mem _
  exact S.cartan.zero_mem

theorem rise_action (i : Node d) (h : X ∈ S.space) : br (S.rise i) X ∈ S.space := by
  obtain ⟨p,hp,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,hc,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add,map_add]
  refine S.space.add_mem (S.positive_le (Submodule.add_mem _
    (cartan_strict (fun i => ⟨_,S.rise_shift i⟩) i hc) (strict_closed i hy))) ?_
  exact (sup_le S.cartan_le S.negative_le) (cross_action (fun j => ⟨_,S.fall_shift j⟩)
    (fun _ _ h => ⟨_,S.negative_shift h⟩) S.cross_mem i hz)

theorem fall_action (i : Node d) (h : X ∈ S.space) : br (S.fall i) X ∈ S.space := by
  obtain ⟨p,hp,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,hc,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add,map_add]
  refine S.space.add_mem (S.space.add_mem
    (S.negative_le (cartan_strict (fun j => ⟨_,S.fall_shift j⟩) i hc)) ?_)
    (S.negative_le (strict_closed i hz))
  exact (sup_le S.cartan_le S.positive_le) (cross_action (fun j => ⟨_,S.rise_shift j⟩)
    (fun _ _ h => ⟨_,S.positive_shift h⟩)
    (fun j k => by rw [br_skew];exact S.cartan.neg_mem (S.cross_mem k j)) i hy)

theorem torus_action (t : TorusPoints L F.rank) (h : X ∈ S.space) :
    conj (S.torus t) X ∈ S.space := by
  obtain ⟨p,hp,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,hc,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  rw [map_add,map_add]
  have aux (R : Node d → Module.End L M) (hr : ∀ a X, Nest R a X → ∃ b, S.Shift b X)
      (x : Module.End L M) (hx : x ∈ strict R) : conj (S.torus t) x ∈ strict R := by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨_,h⟩ := h
      obtain ⟨_,hs⟩ := hr _ _ h
      rw [hs.character]
      exact Submodule.smul_mem _ _ h.mem
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h g => rw [map_add];exact Submodule.add_mem _ h g
    | smul a _ _ h => rw [map_smul];exact Submodule.smul_mem _ a h
  refine S.space.add_mem (S.space.add_mem (S.cartan_le ?_)
    (S.positive_le (aux _ (fun _ _ h => ⟨_,S.positive_shift h⟩) _ hy)))
    (S.negative_le (aux _ (fun _ _ h => ⟨_,S.negative_shift h⟩) _ hz))
  clear h hp
  induction hc using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    rw [(S.H_shift a).character]
    exact S.cartan.smul_mem _ (S.H_mem _)
  | zero => rw [map_zero];exact S.cartan.zero_mem
  | add _ _ _ _ h g => rw [map_add];exact S.cartan.add_mem h g
  | smul a _ _ h => rw [map_smul];exact S.cartan.smul_mem a h

variable [CharZero L]

theorem flow_action (hn : IsNilpotent Y)
    (ha : ∀ {z}, z ∈ S.space → br Y z ∈ S.space) (t : L) (hx : X ∈ S.space) :
    conj (flow hn t) X ∈ S.space := by
  rw [conj_flow,expAt,series,LinearMap.sum_apply]
  refine S.space.sum_mem fun n hn' => ?_
  clear hn'
  rw [LinearMap.smul_apply]
  apply S.space.smul_mem
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,LinearMap.smul_apply]
    exact S.space.smul_mem _ (ha ih)

theorem stable {u : (Module.End L M)ˣ} (hu : u ∈ S.group) (hx : X ∈ S.space) :
    conj u X ∈ S.space := by
  have p : ∀ z ∈ S.group, ∀ X ∈ S.space, conj z X ∈ S.space ∧ conj z⁻¹ X ∈ S.space := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | one => intro X h;rw [inv_one,conj_one];exact ⟨h,h⟩
    | inv u _ ih => intro X h;rw [inv_inv];exact (ih X h).symm
    | mul u v _ _ ih jh =>
      intro X h
      rw [mul_inv_rev,conj_mul,conj_mul]
      exact ⟨(ih _ (jh X h).1).1,(jh _ (ih X h).2).2⟩
    | mem u hu =>
      intro X h
      rcases hu with ⟨t,rfl⟩|⟨i,t,rfl⟩|⟨i,t,rfl⟩
      · rw [← map_inv];exact ⟨S.torus_action _ h,S.torus_action _ h⟩
      · rw [← flow_neg]
        exact ⟨S.flow_action _ (S.rise_action i) _ h,S.flow_action _ (S.rise_action i) _ h⟩
      rw [← flow_neg]
      exact ⟨S.flow_action _ (S.fall_action i) _ h,S.flow_action _ (S.fall_action i) _ h⟩
  exact (p u hu X hx).1

#print axioms rise_action
#print axioms stable
end PhaseTwo.Manuscript.Forms.Construction.Operators
