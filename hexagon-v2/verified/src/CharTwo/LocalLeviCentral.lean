import CharTwo.LocalLeviGroup
import CharTwo.PerpFull

/-!
# Centralizing the coroot and absorbing the original torus

The generated group centralizes the original coroot. On the whole
group conjugation by the ambient torus is already realized by the
smaller torus whenever the latter has full action on the parameters.
In particular every intermediate subgroup containing the smaller
torus is normalized by the original one.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b : F.P} {J : Subgroup (G.Point K)} {v : G.lie}

def centralLine (d : F.Data) (a : F.P) := Set.range
  (fun z : Kˣ => F.T.τ (cocharacter (d.coroot a) z))

def lineCentralizer (d : F.Data) (a : F.P) := Subgroup.centralizer (d.centralLine a)

theorem torus_lineCentralizer (d : F.Data) (a : F.P) : F.T.τ.range ≤ d.lineCentralizer a := by
  rintro _ ⟨t,rfl⟩
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨z,rfl⟩
  rw [← map_mul,mul_comm,map_mul]

theorem lineCentralizer_ad (hv : v ∈ subgroupLie (d.lineCentralizer a)) (z : Kˣ) :
    localAd (F.T.τ (cocharacter (d.coroot a) z)) v = v := by
  let t := F.T.τ (cocharacter (d.coroot a) z)
  apply Subtype.ext
  apply Dual.ext
  intro x
  rw [localAd,Hom.tangent_apply]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hv
  intro y hy
  have he := Subgroup.mem_centralizer_iff.mp hy t ⟨z,rfl⟩
  rw [map_sub,← Hom.point_eval,conjugate_at,inv_inv,he,mul_inv_cancel_right,sub_self]

theorem lineCentralizer_weight [Infinite K] (hv : v ∈ subgroupLie (d.lineCentralizer a))
    (hw : F.T.Weight b v) (hn : v ≠ 0) : Lattice.pair b (d.coroot a) = 0 := by
  apply powers_separate (K := K)
  intro z
  have he := lineCentralizer_ad hv z
  rw [hw,character_pair] at he
  exact Units.ext (smul_left_injective K hn (he.trans (one_smul K v).symm))

namespace LeviInput
variable (L : LeviInput p a)

theorem line_perp (e : Bool) (hb : b ∈ d.perp d.roots a) :
    Lattice.pair (signed e b) (d.coroot a) = 0 := by
  have hp := (Finset.mem_filter.mp hb).2
  cases e
  · exact (neg_pair _ _).trans (by rw [hp,neg_zero])
  exact hp

theorem centralizes : L.subgroup ≤ d.lineCentralizer a := by
  apply L.subgroup_le (Hull.centralizer_closed _) (L.torus_le.trans (d.torus_lineCentralizer a))
  intro e b hb x
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ ⟨z,rfl⟩
  apply mul_inv_eq_iff_eq_mul.mp
  rw [(line p e b hb).scales,character_pair,line_perp e hb,zpow_zero,Units.val_one,one_mul]

theorem kernel_centralizes {t : TorusPoints K F.rank} (ht : ∀ b ∈ d.perp d.roots a,
    character b t = 1) : L.subgroup ≤ Subgroup.centralizer {F.T.τ t} := by
  apply L.subgroup_le (Hull.centralizer_closed _)
  · intro g hg
    obtain ⟨t',rfl⟩ := L.torus_le hg
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    rw [← map_mul,mul_comm,map_mul]
  intro e b hb x
  apply Subgroup.mem_centralizer_iff.mpr
  rintro _ rfl
  have he : character (signed e b) t = 1 := by
    cases e
    · exact (character_neg _ _).trans (by rw [ht _ hb,inv_one])
    exact ht b hb
  apply mul_inv_eq_iff_eq_mul.mp
  rw [(line p e b hb).scales,he,Units.val_one,one_mul]

theorem normalizes (hf : L.Full) (hs : L.S.τ.range ≤ J) (hj : J ≤ L.subgroup) :
    Hull.Normalizes F.T.τ.range J := by
  rintro _ ⟨t,rfl⟩ y hy
  obtain ⟨s,he⟩ := hf t
  obtain ⟨u,hu,hu'⟩ := L.incl s
  have hk : ∀ b ∈ d.perp d.roots a, character b (u⁻¹*t) = 1 := by
    intro b hb
    rw [character_mul,character_inv,hu',he _ hb,inv_mul_cancel]
  have hm := Subgroup.mem_centralizer_iff.mp (L.kernel_centralizes hk (hj hy)) _ rfl
  rw [map_mul,map_inv] at hm
  have hc : F.T.τ t*y*(F.T.τ t)⁻¹ = L.S.τ s*y*(L.S.τ s)⁻¹ := by
    rw [← hu]
    have he := congrArg (fun w => F.T.τ u * w * (F.T.τ t)⁻¹) hm
    simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using he
  rw [hc]
  exact J.mul_mem (J.mul_mem (hs ⟨s,rfl⟩) hy) (J.inv_mem (hs ⟨s,rfl⟩))

end LeviInput
end
end CharTwo.AffineGroup.Flag.Data
