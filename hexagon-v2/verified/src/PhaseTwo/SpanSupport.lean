import PhaseTwo.SpanVertex
import PhaseTwo.RepArc

/-! # The torus cutting out all factors active on a given orbit -/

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


def Active (F : G.Flag) (W : Submodule K G.lie) (a : F.P) : Prop :=
  ∃ v ∈ W, v ≠ 0 ∧ F.T.Weight a v

def Supported (d : F.Data) (W : Submodule K G.lie) (b : F.P) : Prop :=
  ∃ a ∈ d.roots, Active F W a ∧ Lattice.pair a (d.coroot b) ≠ 0

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem Active.move (h : Active F W a) (hs : Stable G W) {w : Module.End ℤ F.P}
    {g : G.Point K} (hg : F.Implements g w) : Active F W (w a) := by
  obtain ⟨v,hv,hn,hw⟩ := h
  exact ⟨localAd g v,hs g hv,(localAdEquiv g).map_ne_zero_iff.mpr hn,hg.adjoint hw⟩

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem Active.neg_iff (hs : Stable G W) (ha : a ∈ d.roots) :
    Active F W (-a) ↔ Active F W a := by
  obtain ⟨g,hg⟩ := d.reflection_normalizes a ha
  constructor
  · intro h
    simpa only [map_neg,d.reflection_neg a ha,neg_neg] using h.move hs hg
  intro h
  simpa only [d.reflection_neg a ha] using h.move hs hg

theorem Active.mem (h : Active F W a) (red : G.Reductive) (d : F.Data)
    (ha : a ≠ 0) {v : G.lie} (hv : F.T.Weight a v) : v ∈ W := by
  let := red.domain
  obtain ⟨u,hu,hne,hw⟩ := h
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨c,hc⟩ := rank.spans ha hw hne hv
  rw [hc]
  exact W.smul_mem _ hu

theorem Active.coroot (h : Active F W a) (red : G.Reductive) (hs : Stable G W)
    (hr : a ∈ d.roots) (r : d.Root a) : r.corootTangent ∈ W := by
  have ha := ((d.positive a).mp hr).1
  have hp := h.mem red d ha r.plus.vector_weight
  have hm := ((Active.neg_iff hs hr).mpr h).mem red d (neg_ne_zero.mpr ha)
    r.minus.vector_weight
  exact W.add_mem (W.add_mem (hs _ hp) (hs _ hm)) hp

structure Cuts (d : F.Data) (W : Submodule K G.lie) {s : ℕ}
    (π : F.P →ₗ[ℤ] CharTwo.Lattice s) : Prop where
  surj : Function.Surjective π
  active : ∀ a, Active F W a → π a = 0
  supported : ∀ b ∈ d.roots, π b = 0 → Supported d W b

theorem exists_cut (red : G.Reductive) (d : F.Data) (hs : Stable G W) :
    ∃ s, ∃ π : F.P →ₗ[ℤ] CharTwo.Lattice s, Cuts d W π := by
  classical
  let f : F.P →ₗ[ℤ] (d.roots → ℤ) :=
    { toFun := fun a b => if Supported d W b.val then 0 else Lattice.pair a (d.coroot b.val)
      map_add' := fun a b => by
        funext i
        simp only [Pi.add_apply,add_pair]
        split <;> simp
      map_smul' := fun c a => by
        funext i
        simp only [Pi.smul_apply,smul_pair,RingHom.id_apply]
        split <;> simp }
  let M := LinearMap.range f
  have hsurj : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  let e := (Module.finBasis ℤ M).equivFun
  let π := e.toLinearMap.comp f.rangeRestrict
  have he (a : F.P) : π a = 0 ↔ f a = 0 := by
    change e (f.rangeRestrict a) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have pos (a : F.P) (ha : a ∈ d.roots) (h : Active F W a) : π a = 0 := by
    rw [he]
    funext b
    change (if Supported d W b.val then 0 else Lattice.pair a (d.coroot b.val)) = 0
    split
    · rfl
    next hn => exact by_contra fun hne => hn ⟨a,ha,h,hne⟩
  refine ⟨_,π,⟨e.surjective.comp hsurj,?_,?_⟩⟩
  · intro a ha
    by_cases hz : a = 0
    · rw [hz,map_zero]
    obtain ⟨v,_,hne,hw⟩ := (show Active F W a from ha)
    have hra := (d.signed_roots red a).mpr ⟨hz,v,hne,hw⟩
    rcases (d.mem_signedRoots a).mp hra with hp|hn
    · exact pos _ hp ha
    have hm := pos _ hn ((Active.neg_iff hs hn).mp (by rw [neg_neg]; exact ha))
    simpa only [map_neg,neg_eq_zero] using hm
  intro b hb hπ
  by_contra hn
  have h := congrFun ((he b).mp hπ) ⟨b,hb⟩
  change (if Supported d W b then 0 else Lattice.pair b (d.coroot b)) = 0 at h
  rw [ite_eq_right hn,(d.reflection b hb).1] at h
  norm_num at h

theorem Cuts.fixed (h : Cuts d W π) (hs : Stable G W) {v : G.lie} (hv : v ∈ W)
    (t : TorusPoints K s) : localAd ((subtorus F.T h.surj).τ t) v = v := by
  apply sub_eq_zero.mp
  change v ∈ LinearMap.ker (localAd ((subtorus F.T h.surj).τ t) - LinearMap.id)
  apply d.weightProj_induction
  intro a
  have hw := d.weightProj_weight a v
  have hm := d.adSplit.proj_mem (S := W) (fun g _ _ hx => hs g hx) hv a
  by_cases hz : d.weightProj a v = 0
  · rw [hz]; exact Submodule.zero_mem _
  have ha : Active F W a := ⟨_,hm,hz,hw⟩
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,
    subtorus_at,hw,character_pull,h.active a ha,character_zero,Units.val_one,one_smul]

end
end PhaseTwo.Span
