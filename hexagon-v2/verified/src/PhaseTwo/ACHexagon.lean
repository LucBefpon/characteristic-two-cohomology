import PhaseTwo.ACSpinOrbit

/-! # The six extremal weights and toral detection in type G₂ -/

namespace CharTwo.PhaseTwo.AC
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


variable {s m : Node d} {p : d.RootGroups} {f : Vec A}

def shortTop (s m : Node d) : F.P := s.val + m.val + s.val

def hexWeight (s m : Node d) : Vec F.P :=
  ![-shortTop s m,-(s.val+m.val),-s.val,0,0,s.val,s.val+m.val,shortTop s m]

section
omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem Hexagon.ne (h : Hexagon d s m) : s ≠ m := edge_ne h.2.1

theorem Hexagon.sm (h : Hexagon d s m) :
    Lattice.pair s.val (d.coroot m.val) = -1 := by
  rw [entry_pair,ite_eq_right h.ne,h.2.1,zero_sub]

theorem Hexagon.ms (h : Hexagon d s m) :
    Lattice.pair m.val (d.coroot s.val) = -3 := by
  rw [entry_pair,ite_eq_right (Ne.symm h.ne),h.2.2,zero_sub]

theorem diag_pair (s : Node d) : Lattice.pair s.val (d.coroot s.val) = 2 :=
  cartan_diag s

theorem Hexagon.top_s (h : Hexagon d s m) :
    Lattice.pair (shortTop s m) (d.coroot s.val) = 1 := by
  rw [shortTop,add_pair,add_pair,diag_pair,h.ms]
  decide

theorem Hexagon.top_m (h : Hexagon d s m) :
    Lattice.pair (shortTop s m) (d.coroot m.val) = 0 := by
  rw [shortTop,add_pair,add_pair,diag_pair,h.sm]
  decide

theorem Hexagon.top_nonzero (h : Hexagon d s m) : shortTop s m ≠ 0 := by
  intro he
  have hz := h.top_s
  rw [he,zero_pair] at hz
  contradiction

theorem Hexagon.fundamental (h : Hexagon d s m) : Fundamental d s (shortTop s m) := by
  intro i
  rcases h.1 i with e | e <;> subst i
  · rw [h.top_s,ite_eq_left rfl]
  rw [h.top_m,ite_eq_right h.ne]

theorem Hexagon.separates (h : Hexagon d s m) :
    Separates d (fun x => x = shortTop s m) := by
  intro χ hc hw x
  have ht := hw (shortTop s m) rfl
  have hs := ht.reflect s (by rw [h.top_s,Int.cast_one]; exact one_ne_zero)
  have hm := hs.reflect m (by rw [h.sm,Int.cast_neg,Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero)
  let a := Lattice.pair x (d.coroot s.val)
  let b := Lattice.pair x (d.coroot m.val)
  have he := hc (x - (2*a+3*b) • s.val - (a+2*b) • m.val) (by
    intro i
    rcases h.1 i with e|e <;> subst i
    · rw [sub_pair,sub_pair,smul_pair,smul_pair,diag_pair,h.ms]
      change a - _ - _ = 0
      ring
    rw [sub_pair,sub_pair,smul_pair,smul_pair,diag_pair,h.sm]
    change b - _ - _ = 0
    ring)
  rwa [map_sub,map_sub,map_zsmul,map_zsmul,hs.value,hm.value,smul_zero,smul_zero,
    sub_zero,sub_zero] at he

theorem Hexagon.root (h : Hexagon d s m) (hs : d.Signed) : shortTop s m ∈ d.roots := by
  have h1 : d.rootReflection m.val s.val = s.val + m.val := by
    rw [reflection_apply,h.sm,neg_smul,one_smul,sub_neg_eq_add]
  have h2 : s.val+m.val ∈ d.roots := by
    rcases hs _ (node_root m) _ (node_root s) with hp|hn
    · rwa [h1] at hp
    have := hs.reflected_positive (node_root m) (node_root s) hn
    rw [h.sm] at this
    omega
  have hp : Lattice.pair (s.val+m.val) (d.coroot s.val) = -1 := by
    rw [add_pair,diag_pair,h.ms]
    decide
  rcases hs _ (node_root s) _ h2 with he|hn
  · rwa [reflection_apply,hp,neg_smul,one_smul,sub_neg_eq_add] at he
  have := hs.reflected_positive (node_root s) h2 hn
  omega

end

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Hexagon.longer (h : Hexagon d s m) :
    d.metric s.val s.val < d.metric m.val m.val := by
  have he := off_length s m
  rw [h.2.1,h.2.2] at he
  have := d.metric_pos ((d.positive _).mp (node_root s)).1
  omega

end
end CharTwo.PhaseTwo.AC
