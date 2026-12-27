import PhaseTwo.SpanLinked

/-! # The active and missing signed roots of a mixed component -/

namespace PhaseTwo.Span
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
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}


structure Block (d : F.Data) (W : Submodule K G.lie) where
  red : G.Reductive
  stable : Stable G W
  z : F.P
  mixed : Mixed d W z

variable (B : Block d W) {c : F.P}

def Block.inside (y : F.P) : Prop :=
  y ∈ d.component d.roots B.z ∨ -y ∈ d.component d.roots B.z

def Block.short (y : F.P) : Prop := B.inside y ∧ Active F W y

def Block.long (y : F.P) : Prop := B.inside y ∧ ¬ Active F W y

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Block.signed (h : B.inside a) : a ∈ d.signedRoots :=
  (d.mem_signedRoots a).mpr (h.imp (fun u => d.component_subset _ _ u) (fun u => d.component_subset _ _ u))

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Block.neg (h : B.inside a) : B.inside (-a) :=
  Or.symm (h.imp_left (by rw [neg_neg]; exact id))

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Block.neg_active (h : B.inside a) : Active F W (-a) ↔ Active F W a := by
  rcases (d.mem_signedRoots _).mp (B.signed h) with hp|hn
  · exact Active.neg_iff B.stable hp
  simpa only [neg_neg] using (Active.neg_iff B.stable hn).symm

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Block.short_neg (h : B.short a) : B.short (-a) :=
  ⟨B.neg h.1,(B.neg_active h.1).mpr h.2⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Block.long_neg (h : B.long a) : B.long (-a) :=
  ⟨B.neg h.1,mt (B.neg_active h.1).mp h.2⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Block.z_long : B.long B.z :=
  ⟨.inl (d.component_self B.mixed.root),B.mixed.missing⟩

include B

theorem Block.rank : d.RootSupport ∧ d.NoDouble := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  exact ⟨rank.support,hd⟩

theorem Block.sign : d.Signed := B.rank.1.signed

theorem Block.witness : ∃ a ∈ d.component d.roots B.z, Active F W a := by
  obtain ⟨y,hy,ha,hp⟩ := B.mixed.support
  exact ⟨y,mem_component.mpr (((Linked.refl hy).step B.mixed.root hp).symm B.rank.1.subsystem),ha⟩

theorem Block.positive_short {y : F.P} (h : y ∈ d.component d.roots B.z) (ha : Active F W y) :
    d.metric B.z B.z = 2 * d.metric y y := by
  obtain ⟨c,hc,hw,hp⟩ := linked_touch B.sign ((mem_component.mp h).symm B.rank.1.subsystem)
  rw [hw.metric]
  exact double_metric B.red B.stable hc B.mixed.root ((hw.active B.stable).mp ha)
    B.mixed.missing hp

theorem Block.positive_long {y : F.P} (h : y ∈ d.component d.roots B.z) (ha : ¬ Active F W y) :
    d.metric B.z B.z = d.metric y y := by
  obtain ⟨a,hm,hx⟩ := B.witness
  obtain ⟨c,hc,hw,hp⟩ := linked_touch B.sign
    (((mem_component.mp hm).symm B.rank.1.subsystem).trans (mem_component.mp h))
  rw [B.positive_short hm hx,hw.metric]
  exact (double_metric B.red B.stable hc (d.component_subset _ _ h)
    ((hw.active B.stable).mp hx) ha hp).symm

theorem Block.short_norm (h : B.short a) :
    d.metric B.z B.z = 2 * d.metric a a := by
  rcases h.1 with hp|hn
  · exact B.positive_short hp h.2
  simpa only [d.metric_neg,metric_neg_right,neg_neg] using B.positive_short hn (B.short_neg h).2

theorem Block.long_norm (h : B.long a) :
    d.metric B.z B.z = d.metric a a := by
  rcases h.1 with hp|hn
  · exact B.positive_long hp h.2
  simpa only [d.metric_neg,metric_neg_right,neg_neg] using B.positive_long hn (B.long_neg h).2

theorem Block.same_norm (h : B.short a) (k : B.short b) :
    d.metric a a = d.metric b b := by
  have := B.short_norm h
  have := B.short_norm k
  omega

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Block.moved_positive (h : B.inside a) :
    ∃ y ∈ d.component d.roots B.z, Moved d a y := by
  rcases h with hp|hn
  · exact ⟨_,hp,Moved.refl d a⟩
  have hm := moved_neg (d.component_subset _ _ hn)
  rw [neg_neg] at hm
  exact ⟨_,hn,hm.symm⟩

theorem Block.moved (h : B.inside a) (k : B.inside b)
    (he : d.metric a a = d.metric b b) : Moved d a b := by
  obtain ⟨x,hx,hu⟩ := B.moved_positive h
  obtain ⟨y,hy,hv⟩ := B.moved_positive k
  apply hu.trans
  refine Moved.trans ?_ hv.symm
  exact linked_move B.sign B.rank.2 (((mem_component.mp hx).symm B.rank.1.subsystem).trans
    (mem_component.mp hy)) (by rw [← hu.metric,← hv.metric,he])

theorem Block.short_move (h : B.short a) (k : B.short b) : Moved d a b :=
  B.moved h.1 k.1 (B.same_norm h k)

theorem Block.long_move (h : B.long a) (k : B.long b) : Moved d a b :=
  B.moved h.1 k.1 ((B.long_norm h).symm.trans (B.long_norm k))

end
end PhaseTwo.Span
