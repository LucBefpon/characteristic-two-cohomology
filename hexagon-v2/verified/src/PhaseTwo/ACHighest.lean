import PhaseTwo.ACIso

/-!
# Highest roots in perpendicular subsystems

The perpendicular step of the cascade preserves the property that each
simple root in the support of a remaining root is still present. A highest
root has maximal squared length in its component.
-/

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


variable {S : Finset F.P}

structure Supported (d : F.Data) (S : Finset F.P) : Prop where
  sub : d.Subsystem S
  support : ∀ x ∈ S, ∀ u : Node d → ℤ, rootSum d u = x →
    ∀ i, u i ≠ 0 → i.val ∈ S

structure HighestCoords (d : F.Data) (S : Finset F.P) where
  a : F.P
  high : Lattice.Highest S a
  u : Node d → ℤ
  v : Node d → ℤ
  roots : rootSum d u = a
  coroots : coSum d v = d.coroot a
  pos : ∀ i, 0 ≤ u i
  copos : ∀ i, 0 ≤ v i
  same : ∀ i, u i = 0 ↔ v i = 0

omit [CharP K 2] [Algebra.FiniteType K A]

omit [IsAlgClosed K] in
theorem supported_full (hs : d.RootSupport) : Supported d d.roots :=
  ⟨hs.subsystem,fun _ _ _ _ i _ => node_root i⟩

theorem Supported.perp (s : Supported d S) (hs : d.RootSupport) (hd : d.NoDouble)
    (hh : Lattice.Highest S a) : Supported d (d.perp S a) := by
  have g : d.Grade S a := ⟨s.sub,hh⟩
  refine ⟨s.sub.perp a,?_⟩
  intro x hx u hu i hi
  obtain ⟨hxr,hz⟩ := Finset.mem_filter.mp hx
  obtain ⟨u',_,hu',_,hp,_⟩ := root_coords hs hd (s.sub.sub hxr)
  have he := rootSum_injective hs (hu'.trans hu.symm)
  subst u'
  have hn (j : Node d) : 0 ≤ u j * Lattice.pair j.val (d.coroot a) := by
    by_cases hj : u j = 0
    · rw [hj,zero_mul]
    exact mul_nonneg (hp j) (g.nonneg (s.support x hxr u hu j hj))
  rw [← hu,rootSum,sum_pair] at hz
  simp only [smul_pair] at hz
  have hle := Finset.single_le_sum (f := fun j : Node d => u j * Lattice.pair j.val (d.coroot a))
    (fun j _ => hn j) (Finset.mem_univ i)
  rw [hz] at hle
  exact Finset.mem_filter.mpr ⟨s.support x hxr u hu i hi,
    (mul_eq_zero.mp (le_antisymm hle (hn i))).resolve_left hi⟩

theorem height_max_dominant (hs : d.RootSupport) (s : d.Subsystem S) (ha : a ∈ S)
    (hm : ∀ b ∈ S, d.metric b b = d.metric a a → d.height b ≤ d.height a)
    (hb : b ∈ S) : 0 ≤ d.metric b a := by
  have hb' := s.sub hb
  have hp : 0 ≤ Lattice.pair a (d.coroot b) := by
    by_contra! hn
    have hlt : d.height a < d.height (d.rootReflection b a) := by
      have he := mul_neg_of_neg_of_pos hn (hs.positive b hb')
      rw [height] at he
      rw [reflection_apply,height,height,sub_pair,smul_pair]
      omega
    rcases s.signed b hb a ha with hr|hr
    · exact (hm _ hr (d.metric_invariant hb' a a)).not_gt hlt
    have ht := hs.positive _ (s.sub hr)
    have hta := hs.positive _ (s.sub ha)
    rw [height,neg_pair] at ht
    rw [height] at hta
    rw [height,height] at hlt
    omega
  have h := mul_nonneg hp (d.metric_nonneg b)
  rw [d.metric_pair hb',d.metric_symm a b] at h
  omega

theorem highest_longest (hs : d.RootSupport) (s : d.Subsystem S) (hh : Lattice.Highest S a)
    (hb : b ∈ d.component S a) : d.metric b b ≤ d.metric a a := by
  let T := d.component S a
  let f := fun z : F.P => d.metric z z
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image T f ⟨b,hb⟩
  let U := T.filter (fun z => f z = f x)
  obtain ⟨y,hy,hmax'⟩ := Finset.exists_max_image U d.height
    ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨hyT,hyx⟩ := Finset.mem_filter.mp hy
  have hm (z : F.P) (hz : z ∈ T) (he : f z = f y) : d.height z ≤ d.height y :=
    hmax' z (Finset.mem_filter.mpr ⟨hz,he.trans hyx⟩)
  have he (z : F.P) (hz : z ∈ AddSubmonoid.closure (T : Set F.P)) : 0 ≤ d.metric z y := by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz => exact height_max_dominant hs (s.component a) hyT hm hz
    | zero => simp [metric]
    | add u v _ _ hu hv => rw [d.index_metric_add]; exact add_nonneg hu hv
  have h := he (a-y) (((s.highest_iff hs.positive).mp hh).2 y hyT)
  have hn := d.metric_nonneg (a-y)
  rw [metric_sub] at h
  rw [metric_sub,d.metric_symm a (a-y),metric_sub,d.metric_symm y (a-y),
    metric_sub,d.metric_symm y a] at hn
  apply (hmax b hb).trans
  rw [← hyx]
  unfold f
  omega

variable (L : HighestCoords d S)

def HighestCoords.nodes (c : HighestCoords d S) : Finset (Node d) :=
  Finset.univ.filter fun i => 0 < c.u i

omit [IsAlgClosed K] in
theorem HighestCoords.mem (i : Node d) : i ∈ L.nodes ↔ 0 < L.u i := by
  simp only [HighestCoords.nodes,Finset.mem_filter,Finset.mem_univ,true_and]

omit [IsAlgClosed K] in
theorem HighestCoords.comem (i : Node d) : i ∈ L.nodes ↔ 0 < L.v i := by
  rw [L.mem]
  have := L.pos i
  have := L.copos i
  have := L.same i
  omega

omit [IsAlgClosed K] in
theorem HighestCoords.active (s : Supported d S) {i : Node d} (hi : i ∈ L.nodes) :
    i.val ∈ S := s.support _ L.high.1 _ L.roots i ((L.mem i).mp hi).ne'

theorem HighestCoords.connected (s : Supported d S) (hs : d.RootSupport)
    {i : Node d} (hi : i ∈ L.nodes) : i.val ∈ d.component S L.a := by
  classical
  let T := d.component S L.a
  let u : Node d → ℤ := fun j => if j.val ∈ T then 0 else L.v j
  have hu (j : Node d) (hj : u j ≠ 0) : Lattice.pair j.val (coSum d u) = 0 := by
    have ht : j.val ∉ T := fun h => hj (ite_eq_left h)
    have hv : L.v j ≠ 0 := fun h => hj ((ite_eq_right ht).trans h)
    have hm := L.active s ((L.comem j).mpr (lt_of_le_of_ne (L.copos _) (Ne.symm hv)))
    have hp (x : F.P) (hx : x ∈ T) : Lattice.pair j.val (d.coroot x) = 0 :=
      (d.pair_zero_iff (s.sub.sub (d.component_subset _ _ hx)) (node_root j)).mp
        (component_orthogonal hx hm ht)
    have he : Lattice.pair j.val (coSum d u) = Lattice.pair j.val (coSum d L.v) := by
      rw [pair_coSum,pair_coSum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.val ∈ T
      · rw [hp _ hk,mul_zero,mul_zero]
      rw [show u k = L.v k from ite_eq_right hk]
    rw [he,L.coroots]
    exact hp _ (d.component_self L.high.1)
  by_contra hn
  have h := cartan_nondegenerate hs hu i
  rw [show u i = L.v i from ite_eq_right hn] at h
  exact ((L.comem i).mp hi).ne' h

theorem HighestCoords.longest (s : Supported d S) (hs : d.RootSupport)
    {i : Node d} (hi : i ∈ L.nodes) :
    d.metric i.val i.val ≤ d.metric L.a L.a :=
  highest_longest hs s.sub L.high (L.connected s hs hi)

end
end CharTwo.PhaseTwo.AC
