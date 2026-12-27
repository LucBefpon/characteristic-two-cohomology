import CharTwo.VertexWall

/-!
# A reflection step in the gallery to the opposite chamber

At the chosen wall exactly one positive root changes sign. The
current root sum therefore pairs to two against that coroot.
-/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data.Chamber
open CharTwo.Lattice
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    (C : d.Chamber)

theorem twice (ha : a ∈ d.roots) (b : F.P) : d.rootReflection a (d.rootReflection a b) = b := by
  rw [← mul_apply_eq_comp,d.reflection_involution a ha,one_apply_eq_self]

theorem signed_reflect (s : d.Signed) (ha : a ∈ d.roots)
    (hb : b ∈ d.roots ∨ -b ∈ d.roots) :
    d.rootReflection a b ∈ d.roots ∨ -d.rootReflection a b ∈ d.roots := by
  rcases hb with h|h
  · exact s _ ha _ h
  have := s _ ha _ h
  rwa [map_neg,neg_neg,or_comm] at this

theorem regular (hb : b ∈ d.roots ∨ -b ∈ d.roots) : C.H b ≠ 0 := by
  rcases hb with h|h
  · exact C.reg b h
  simpa only [map_neg,neg_ne_zero] using C.reg _ h

def reflect (s : d.Signed) (ha : a ∈ d.roots) : d.Chamber where
  H := C.H.comp (d.rootReflection a)
  reg _ hb := C.regular (s _ ha _ hb)

theorem mem_reflect (s : d.Signed) (ha : a ∈ d.roots) :
    b ∈ (C.reflect s ha).R ↔ d.rootReflection a b ∈ C.R := by
  rw [mem,mem]
  refine and_congr ⟨signed_reflect s ha,fun hb => ?_⟩ Iff.rfl
  simpa only [twice ha] using signed_reflect s ha hb

theorem total_reflect (s : d.Signed) (ha : a ∈ d.roots) :
    (C.reflect s ha).total = d.rootReflection a C.total := by
  rw [total,total,map_sum]
  apply Finset.sum_bij (fun b _ => d.rootReflection a b)
  · exact fun _ hb => (C.mem_reflect s ha).mp hb
  · intro b _ c _ he
    rw [← twice ha b,he,twice ha c]
  · intro b hb
    exact ⟨_,(C.mem_reflect s ha).mpr (by rw [twice ha b];exact hb),twice ha b⟩
  exact fun b _ => (twice ha b).symm

structure Wall (C : d.Chamber) (a : F.P) : Prop where
  pos : a ∈ d.roots
  mem : a ∈ C.R
  away : ∀ b ∈ C.R, b ≠ a → d.rootReflection a b ∈ C.R

theorem wall (s : d.Signed) (hp : d.PositiveHeights) (hr : d.NoDouble)
    (hne : C.rest.Nonempty) : ∃ a, C.Wall a := by
  obtain ⟨a,T,ha,ha',hm,hlt⟩ := C.extreme hp hr hne
  refine ⟨a,ha,ha',fun b hb hba => ?_⟩
  have hs := signed_reflect s ha (C.mem.mp hb).1
  refine C.mem.mpr ⟨hs,?_⟩
  rcases (C.regular hs).lt_or_gt with h|h
  · have hn : -d.rootReflection a b ∈ C.R := C.mem.mpr
      ⟨by rw [neg_neg,or_comm];exact hs,by rw [map_neg];omega⟩
    have h' := hm _ hn
    have := hlt b hb hba
    rw [d.reflection_apply,neg_sub,map_sub,map_sub,map_zsmul,map_zsmul,
      smul_eq_mul,smul_eq_mul,sub_mul,mul_sub,mul_assoc,mul_left_comm (T a)] at h'
    omega
  exact h

namespace Wall
variable {C} (w : C.Wall a)
include w

theorem neg_absent : -a ∉ C.R := by
  intro h
  have := C.pos h
  have := C.pos w.mem
  rw [map_neg] at *
  omega

theorem permutes (hb : b ∈ C.R.erase a) : d.rootReflection a b ∈ C.R.erase a := by
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hb
  refine Finset.mem_erase.mpr ⟨fun he => ?_,w.away _ hm hn⟩
  apply w.neg_absent
  have hent : -a = b := (d.reflection_neg a w.pos).symm.trans
    ((congrArg (d.rootReflection a) he.symm).trans (twice w.pos b))
  rw [hent]
  exact hm

theorem paired : Lattice.pair C.total (d.coroot a) = 2 := by
  have hz : ∑ b ∈ C.R.erase a, Lattice.pair b (d.coroot a) = 0 := by
    have he : ∑ b ∈ C.R.erase a, Lattice.pair b (d.coroot a) =
        ∑ b ∈ C.R.erase a, -Lattice.pair b (d.coroot a) := by
      apply Finset.sum_bij (fun b _ => d.rootReflection a b)
      · exact fun _ hb => w.permutes hb
      · intro b _ c _ he
        rw [← twice w.pos b,he,twice w.pos c]
      · exact fun b hb => ⟨_,w.permutes hb,twice w.pos b⟩
      intro b _
      rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection _ w.pos).1]
      omega
    rw [Finset.sum_neg_distrib] at he
    omega
  rw [total,sum_pair,← Finset.sum_erase_add _ _ w.mem,hz,zero_add,(d.reflection _ w.pos).1]

theorem step (s : d.Signed) :
    (C.reflect s w.pos).rest = C.rest.erase ⟨a,w.pos⟩ := by
  ext i
  rw [mem_rest,mem_reflect,Finset.mem_erase,mem_rest]
  constructor
  · intro hi
    have hn : i ≠ ⟨a,w.pos⟩ := by
      intro he
      rw [he] at hi
      exact w.neg_absent (by simpa only [d.reflection_neg _ w.pos] using hi)
    have hn' : d.rootReflection a i.val ≠ a := by
      intro he
      have hi' : i.val = -a := by rw [← twice w.pos i.val,he,d.reflection_neg _ w.pos]
      exact s.asymmetric w.pos (hi' ▸ i.property)
    exact ⟨hn,by simpa only [twice w.pos] using w.away _ hi hn'⟩
  rintro ⟨hn,hi⟩
  exact w.away _ hi (fun he => hn (Subtype.ext he))

end Wall

def initial (hp : d.PositiveHeights) : d.Chamber where
  H := d.linearHeight
  reg _ ha := (hp _ ha).ne'

theorem initial_R (hp : d.PositiveHeights) : (initial hp).R = d.roots := by
  ext a
  constructor
  · intro h
    exact (initial hp).original h (T := d.linearHeight) hp ((initial hp).pos h)
  exact fun ha => (initial hp).mem.mpr ⟨Or.inl ha,hp _ ha⟩

theorem initial_rest (hp : d.PositiveHeights) : (initial hp).rest = Finset.univ := by
  ext i
  rw [mem_rest,initial_R,iff_true_intro i.property,iff_true_intro (Finset.mem_univ i)]

end CharTwo.AffineGroup.Flag.Data.Chamber
