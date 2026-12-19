import CharTwo.LocalLeviPositive

/-!
# Coroots in the perpendicular torus

The restricted cocharacters preserve all the Cartan pairings,
not just the diagonal ones. The opposite parameter representative
belongs to the smaller group and gives the required reflection on
its full character lattice.
-/
namespace CharTwo.AffineGroup.Flag.Data.LeviInput
noncomputable section
set_option autoImplicit false
open CharTwo.Lattice
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b : F.P} (L : LeviInput p a)

def y (i : Lattice L.rank) : Lattice L.rank :=
  if hi : i ∈ L.roots then
    (L.coroot _ (Finset.mem_image.mp hi).choose_spec.1).choose
  else 0

theorem y_apply (hb : b ∈ d.perp d.roots a) (z : Kˣ) :
    L.S.τ (cocharacter (L.y (L.restrict b)) z) = F.T.τ (cocharacter (d.coroot b) z) := by
  have hi : L.restrict b ∈ L.roots := Finset.mem_image_of_mem _ hb
  let x := (Finset.mem_image.mp hi).choose
  have hx := (Finset.mem_image.mp hi).choose_spec
  have he : x = b := L.inj_on hx.1 hb hx.2
  rw [y,dite_eq_left hi]
  exact ((L.coroot x hx.1).choose_spec z).trans (by rw [he])

theorem pairing [Infinite K] (hb : b ∈ d.perp d.roots a) (x : F.P) :
    Lattice.pair (L.restrict x) (L.y (L.restrict b)) = Lattice.pair x (d.coroot b) := by
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  obtain ⟨u,hu,he⟩ := L.incl (cocharacter (L.y (L.restrict b)) z)
  rw [L.y_apply hb] at hu
  rw [zpow_sub,← character_pair,← character_pair,← he,F.T.injective hu,mul_inv_cancel]

theorem restriction [Infinite K] :
    Lattice.Restriction d.coroot L.y (d.perp d.roots a) L.roots L.restrict :=
  ⟨rfl,L.inj_on,fun x _ _ hb => L.pairing hb x⟩

theorem diagonal [Infinite K] (hb : b ∈ d.perp d.roots a) :
    Lattice.pair (L.restrict b) (L.y (L.restrict b)) = 2 :=
  (L.pairing hb b).trans (d.reflection _ (Finset.mem_filter.mp hb).1).1

variable [CharP K 2]

theorem representative_in (hb : b ∈ d.perp d.roots a) :
    (p.root b (Finset.mem_filter.mp hb).1).n ∈ L.subgroup := by
  rw [Root.representative]
  exact L.subgroup.mul_mem (L.subgroup.mul_mem (L.line_sub true hb 1) (L.line_sub false hb 1))
    (L.line_sub true hb 1)

def n (hb : b ∈ d.perp d.roots a) : L.D.Point K :=
  Hull.member L.subgroup (L.representative_in hb)

theorem incl_n (hb : b ∈ d.perp d.roots a) :
    L.i.point (L.n hb) = (p.root b (Finset.mem_filter.mp hb).1).n := rfl

theorem conjugation (hb : b ∈ d.perp d.roots a) (t : TorusPoints K L.rank) :
    (L.n hb)⁻¹ * L.torusChart.τ t * L.n hb =
      L.torusChart.τ (t * (cocharacter (L.y (L.restrict b)) (character (L.restrict b) t))⁻¹) := by
  apply Hull.point_inj L.subgroup
  change L.i.point _ = L.i.point _
  rw [map_mul,map_mul,map_inv,L.incl_n,L.incl_torus,L.incl_torus,map_mul,map_inv,L.y_apply hb]
  obtain ⟨u,hu,hu'⟩ := L.incl t
  let q := p.root b (Finset.mem_filter.mp hb).1
  have he := q.conjugate_n u
  have hi : cocharacter (d.coroot b) (character b u)⁻¹ =
      (cocharacter (d.coroot b) (character b u))⁻¹ := funext fun _ => inv_zpow _ _
  rw [hi,hu,hu' b,map_inv] at he
  have h' := congrArg (fun x => q.n⁻¹ * x * L.S.τ t) he
  simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] at h'
  rw [mul_assoc,h',← L.y_apply hb,← map_inv,← map_mul,mul_comm,map_mul,map_inv]

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem reflection (hf : L.Full) (r : d.RootRank) (hr : d.NoDouble)
    (h : p.RootSpaces) (i : Lattice L.rank) (hi : i ∈ L.roots) :
    (L.flag hf r hr h).Coroot i (L.y i) := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨L.diagonal hb,L.n hb,L.conjugation hb⟩

end
end CharTwo.AffineGroup.Flag.Data.LeviInput
