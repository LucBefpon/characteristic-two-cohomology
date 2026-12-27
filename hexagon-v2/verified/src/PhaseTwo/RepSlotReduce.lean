import PhaseTwo.RepSlots

/-!
# Reduction to a new section

Every nonzero class modulo a full layer has a representative of no larger
height with an active section whose highest line is new.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X) (r : Retract X Y)

variable {u e} {P T : Submodule K B} (h : FullSlots u e P) (hex : d.Expansion)
    (p : d.SectionData) (le : P ≤ T) (ht : Weights.Stable X.rep.onPoints T)

include h hex p le ht in
theorem active_slot_aux (n : ℕ) (x : B) (hx : x ∈ d.W X.rep ((n : ℤ) - 1))
    (hxT : x ∈ T) (hxP : x ∉ P) :
    ∃ i : face d J, faceLine u i ∈ T ∧ faceLine u i ∉ P ∧ d.height i.val ≤ (n : ℤ) - 1 ∧
      ∃ y : d.W X.rep (d.height i.val), x - y.val ∈ P ∧ e.slot _ i y ≠ 0 := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_sub,e.bottom,Submodule.mem_bot] at hx
    exact (hxP (by rw [hx]; exact P.zero_mem)).elim
  | succ n ih =>
    rw [show ((n.succ : ℕ) : ℤ) - 1 = n by omega] at hx ⊢
    obtain ⟨y,hy,hzero,_⟩ := strip_slots h hex ⟨x,hx⟩
    change x - y.val ∈ P at hy
    have hyT : y.val ∈ T := (sub_sub_cancel x y.val) ▸ T.sub_mem hxT (le hy)
    by_cases hm : ∃ i, e.slot n i y ≠ 0
    · obtain ⟨i,hi⟩ := hm
      have he := slot_height e hi
      refine ⟨i,faceLine_mem_of_slot u e p ht hyT hi,fun hh => hi (hzero i hh),he.le,?_⟩
      rw [he]
      exact ⟨y,hy,hi⟩
    push Not at hm
    have hv : y.val ∈ d.W X.rep ((n : ℤ) - 1) := by
      rw [← e.empty]
      exact ⟨y.property,fun i _ => hm i⟩
    have hyP : y.val ∉ P := fun hp => hxP ((sub_add_cancel x y.val) ▸ P.add_mem hy hp)
    obtain ⟨i,hi,hp,hi',z,hz,hz'⟩ := ih y.val hv hyT hyP
    refine ⟨i,hi,hp,by omega,z,?_,hz'⟩
    exact (sub_add_sub_cancel x y.val z.val) ▸ P.add_mem hy hz

include h hex p le ht in
theorem active_slot (x : B) (hxT : x ∈ T) (hxP : x ∉ P) :
    ∃ i : face d J, faceLine u i ∈ T ∧ faceLine u i ∉ P ∧
      ∃ y : d.W X.rep (d.height i.val), x - y.val ∈ P ∧ e.slot _ i y ≠ 0 := by
  obtain ⟨m,hm⟩ := d.W_exhaustive X.rep x
  obtain ⟨i,hi,hp,_,hy⟩ := active_slot_aux h hex p le ht (m.toNat+1) x
    (d.W_mono X.rep (by omega) hm) hxT hxP
  exact ⟨i,hi,hp,hy⟩

include h hex p le ht in
theorem active_component (hs : Weights.Stable X.rep.onPoints P) {m : ℤ} (x : d.W X.rep m) (hxT : x.val ∈ T) (hxP : x.val ∉ P) :
    ∃ i : face d J, faceLine u i ∈ T ∧ faceLine u i ∉ P ∧
      (d.height i.val < m ∨ e.slot m i x ≠ 0) := by
  obtain ⟨i,hi,hp,y,hy,hye⟩ := active_slot h hex p le ht x.val hxT hxP
  refine ⟨i,hi,hp,?_⟩
  by_cases hm : d.height i.val = m
  · subst m
    right
    intro hz
    have hn : e.slot _ i (x - y) ≠ 0 := by
      rw [map_sub,hz,zero_sub]
      exact neg_ne_zero.mpr hye
    exact hp (faceLine_mem_of_slot u e p hs hy hn)
  left
  by_contra! hle
  let z : d.W X.rep (d.height i.val) := ⟨x.val,d.W_mono X.rep hle x.property⟩
  have hz : e.slot _ i z = 0 := by
    have ha : z.val ∈ e.stage (d.height i.val) ∅ := by
      rw [e.empty]
      exact d.W_mono X.rep (by omega) x.property
    exact ha.choose_spec i (Finset.notMem_empty i)
  have hn : e.slot _ i (z - y) ≠ 0 := by
    rw [map_sub,hz,zero_sub]
    exact neg_ne_zero.mpr hye
  exact hp (faceLine_mem_of_slot u e p hs hy hn)


end PhaseTwo.Rep
