import CharTwo.PerpTorus
import CharTwo.PerpMinor

/-!
# Torus, defining equation and character restriction for every central form

If a root is twice a character, its differential is zero and we retain
the whole torus. Otherwise the pairing to two gives a dual cocharacter
of pairing one. The resulting kernel torus has the required tangent
space and preserves all the perpendicular root directions.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {p : d.RootGroups} {a : F.P} (g : d.DominantRoot a)

namespace DominantRoot
include g in
theorem dichotomy : (∃ b : F.P, a = b+b) ∨ ∃ v : F.Y, Lattice.pair a v = 1 := by
  by_cases he : ∀ i, a i % 2 = 0
  · left
    exact ⟨fun i => a i / 2,funext fun i => by
      simp only [Pi.add_apply]
      have := he i
      omega⟩
  right
  obtain ⟨i,hi⟩ := not_forall.mp he
  refine ⟨unitVector i + (-(a i / 2)) • d.coroot a,?_⟩
  rw [pair_add,pair_unit,pair_zsmul,g.two]
  omega

variable [CharP K 2]

theorem even_vanish {b : F.P} (he : a = b+b) {x : G.lie}
    (ht : x ∈ subgroupLie F.T.τ.range) : F.T.dChar a x = 0 := by
  rw [he,F.T.dChar_add ht,CharTwo.add_self_eq_zero]

theorem full_input (p : d.RootGroups) {b : F.P} (he : a = b+b) :
    ∃ L : LeviInput p a, L.Full := by
  let L : LeviInput p a := {
    rank := F.rank
    S := F.T
    restrict := LinearMap.id
    incl := fun t => ⟨t,rfl,fun _ => rfl⟩
    inj := fun _ _ h => h
    coroot := fun b _ => ⟨d.coroot b,fun _ => rfl⟩
    tangent := le_antisymm (fun _ hx => ⟨hx,LinearMap.mem_ker.mpr (even_vanish he hx)⟩) inf_le_left
    c := 1
    origin := map_one _
    torus := fun _ => map_one (G.rightPull _)
    upper := fun _ _ _ => map_one (G.rightPull _)
    lower := fun _ _ _ => map_one (G.rightPull _)
    points := fun _ h _ => h
    cuts := fun _ hx => ⟨hx.1,LinearMap.mem_ker.mpr (even_vanish he hx.1)⟩ }
  exact ⟨L,fun t => ⟨t,fun _ _ => rfl⟩⟩

variable [IsAlgClosed K]
include g in
theorem cut_input (p : d.RootGroups) (sep : G.separating) (D : Cut a) {c : A} (hc : F.Minor a c) :
    ∃ L : LeviInput p a, L.Full := by
  have hp (b : F.P) (hb : b ∈ d.perp d.roots a) : Lattice.pair a (d.coroot b) = 0 :=
    (d.pair_zero_iff g.root (Finset.mem_filter.mp hb).1).mpr (Finset.mem_filter.mp hb).2
  let L : LeviInput p a := {
    rank := D.rank
    S := F.T.cutTorus D
    restrict := D.restrict
    incl := fun t => ⟨pullPoints K D.restrict t,rfl,character_pull D.restrict t⟩
    inj := fun _ hb => D.inj g.two hb
    coroot := fun b hb =>
      ⟨dualMap D.sectionMap (d.coroot b),fun z => congrArg F.T.τ (D.cochar (hp b hb) z)⟩
    tangent := F.T.cut_tangent D
    c := c
    origin := hc.norm
    torus := fun t => by
      rw [Torus.cut_apply,hc.torus,character_neg,D.killed,inv_one,Units.val_one,one_smul]
    upper := fun b hb => hc.perpendicular sep (p.root _ (Finset.mem_filter.mp hb).1)
      (Finset.mem_filter.mp hb).1 (hp b hb)
    lower := fun _ hb x => hc.lower _ ((p.root _ (Finset.mem_filter.mp hb).1).negative x)
    points := by
      rintro _ ⟨t,rfl⟩ h
      rw [hc.on_torus,character_neg] at h
      exact F.T.cut_mem D (inv_eq_one.mp (Units.ext h))
    cuts := by
      rintro x ⟨hx,hk⟩
      change G.jetCovector c x = 0 at hk
      rw [hc.differential hx,neg_eq_zero] at hk
      exact ⟨hx,hk⟩ }
  refine ⟨L,fun t => ?_⟩
  obtain ⟨z,hz⟩ := roots_units (character a t) (n := 2) (by decide)
  let u := t * (cocharacter (d.coroot a) z)⁻¹
  have hu : character a u = 1 := by
    rw [show u = _ from rfl,character_mul,character_inv,character_pair,g.two,zpow_ofNat,hz,
      mul_inv_cancel]
  refine ⟨pullPoints K D.sectionMap u,fun b hb => ?_⟩
  change character (D.restrict b) _ = _
  rw [← character_pull,D.recover hu,show u = _ from rfl,character_mul,character_inv,
    character_pair,(Finset.mem_filter.mp hb).2,zpow_zero,inv_one,mul_one]

variable [Algebra.FiniteType K A]
include g

theorem levi_input (h : p.RootSpaces) (ht : F.T.SelfCentralizing) (red : G.Reductive) :
    ∃ L : LeviInput p a, L.Full := by
  rcases g.dichotomy with ⟨b,hb⟩|⟨v,hv⟩
  · exact full_input p hb
  let := red.domain
  obtain ⟨D⟩ := cut_exists hv
  obtain ⟨c,hc⟩ := h.realize ht red ⟨a,g.self_dual h ht⟩
  exact g.cut_input p (G.separating_of_smooth red.smooth) D hc

end DominantRoot
end
end CharTwo.AffineGroup.Flag.Data
