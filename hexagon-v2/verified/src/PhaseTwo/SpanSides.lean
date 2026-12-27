import PhaseTwo.SpanHeights

/-! # Triangular density in the two stabilizers of a highest line -/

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
open CharTwo.Extension.OrbitGeometry


open CharTwo.Symbol.Integral

def triDirections (F : G.Flag) (U L : Subgroup (G.Point K)) : AddSubmonoid G.lie where
  carrier := {v | ∃ x y z : G.lie, Along U x ∧ Along (F.T.τ.range : Set (G.Point K)) y ∧
    Along L z ∧ x+y+z = v}
  zero_mem' := ⟨0,0,0,Along.zero U.one_mem,Along.zero F.T.τ.range.one_mem,
    Along.zero L.one_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,z,hx,hy,hz,rfl⟩ ⟨x',y',z',hx',hy',hz',rfl⟩
    refine ⟨_,_,_,hx.add hx' (fun _ hu _ hv => U.mul_mem hu hv),
      hy.add hy' (fun _ hu _ hv => F.T.τ.range.mul_mem hu hv),
      hz.add hz' (fun _ hu _ hv => L.mul_mem hu hv),?_⟩
    rw [add_add_add_comm x x' y y',add_add_add_comm]

theorem triangular_dense (red : G.Reductive) (d : F.Data) {U L : Subgroup (G.Point K)}
    (hU : ∀ b ∈ d.roots, ∀ (q : F.Parameter b) (t : K), q.u t ∈ U)
    (hL : ∀ b ∈ d.roots, ∀ (q : F.Parameter (-b)) (t : K), q.u t ∈ L) :
    G.AllDirections {g | ∃ u ∈ U, ∃ t, ∃ v ∈ L, u * F.T.τ t * v = g} := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hp : p.RootSpaces := rank.spaces hd
  have weight {a : F.P} {v : G.lie} (hw : F.T.Weight a v) (hn : v ≠ 0) :
      v ∈ triDirections F U L := by
    by_cases ha : a = 0
    · rw [ha] at hw
      exact ⟨0,v,0,Along.zero U.one_mem,⟨_,F.T.line_velocity (rank.central _ hw),
        fun _ => ⟨_,rfl⟩⟩,Along.zero L.one_mem,by simp⟩
    rcases hp.support a ha v hn hw with ha|ha
    · obtain ⟨c,rfl⟩ := hp.plus _ ha _ hw
      exact ⟨_,0,0,⟨_,HasVelocity.parameter (p.root _ ha).plus c,
        fun _ => hU _ ha _ _⟩,Along.zero F.T.τ.range.one_mem,Along.zero L.one_mem,by simp⟩
    obtain ⟨c,rfl⟩ := hp.minus _ ha _ (by rw [neg_neg]; exact hw)
    exact ⟨0,0,_,Along.zero U.one_mem,Along.zero F.T.τ.range.one_mem,
      ⟨_,HasVelocity.parameter (p.root _ ha).minus c,fun _ => hL _ ha _ _⟩,by simp⟩
  intro x
  obtain ⟨S,v,hv,he⟩ := F.T.ad_expansion x
  have hm : x ∈ triDirections F U L := he ▸
    (triDirections F U L).sum_mem (fun i hi => weight (hv i hi).1 (hv i hi).2)
  obtain ⟨_,_,_,⟨u,hu,mu⟩,⟨t,ht,mt⟩,⟨l,hl,ml⟩,rfl⟩ := hm
  refine ⟨_,(hu.mul ht).mul hl,fun s => ?_⟩
  obtain ⟨b,hb⟩ := mt s
  exact ⟨u s,mu s,b,l s,ml s,by rw [hb]⟩

variable (B : Block d W)

def Block.side (e : G.lie) (a : F.P) : Subgroup (G.Point K) where
  carrier := {g | localAd g e = e ∧ ∀ v ∈ B.core, d.weightProj a (localAd g v) = d.weightProj a v}
  one_mem' := ⟨localAd_one _,fun _ _ => by rw [localAd_one]⟩
  mul_mem' := by
    rintro u v ⟨hu,pu⟩ ⟨hv,pv⟩
    exact ⟨by rw [localAd_mul,hv,hu],fun x hx => by rw [localAd_mul,pu _ (B.core_stable v hx),pv _ hx]⟩
  inv_mem' := by
    rintro u ⟨hu,pu⟩
    constructor
    · simpa only [← localAd_mul,inv_mul_cancel,localAd_one] using
        (congrArg (localAd u⁻¹) hu).symm
    intro x hx
    simpa only [← localAd_mul,mul_inv_cancel,localAd_one] using
      (pu _ (B.core_stable u⁻¹ hx)).symm

variable {B}

theorem Peak.dense (h : Peak B a) {e f : G.lie}
    (he : F.T.Weight a e) (hf : F.T.Weight (-a) f) :
    G.AllDirections {g | ∃ u ∈ B.side e (-a), ∃ t, ∃ v ∈ B.side f a,
      u * F.T.τ t * v = g} := by
  apply triangular_dense B.red d
  · intro b hb q t
    have hp := B.rank.1.positive _ hb
    exact ⟨h.fixed (B.core_short h.short he) he q (.inl ⟨rfl,hp⟩) t,
      fun _ hv => h.proj hv q (.inl ⟨neg_pair _ _,hp⟩) t⟩
  intro b hb q t
  have hn : d.height (-b) < 0 := by
    rw [show d.height (-b) = -d.height b from neg_pair _ _]
    exact neg_neg_of_pos (B.rank.1.positive _ hb)
  exact ⟨h.fixed (B.core_short (B.short_neg h.short) hf) hf q (.inr ⟨neg_pair _ _,hn⟩) t,
    fun _ hv => h.proj hv q (.inr ⟨rfl,hn⟩) t⟩

end
end PhaseTwo.Span
