import PhaseTwo.RepRootStrings

/-!
# The top correction is precisely the positive middle-line lift
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)
local notation "Up" => g.up h

theorem peak_project (q : F.Parameter c) (hc : c ≠ 0) (hu : F.T.Weight b u) (z : K) :
    d.weightProj b (localAd (q.u z) u) = u := by
  obtain ⟨N,hN,he⟩ := q.expansion u
  rw [he,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [q.term_zero,pow_zero,one_smul,d.weightProj_same hu]
  intro n _ hn
  have h : b ≠ b + (n:ℤ) • c := fun he =>
    smul_ne_zero (by omega : (n:ℤ) ≠ 0) hc (add_eq_left.mp he.symm)
  rw [map_smul,d.weightProj_other h (q.term_weight hu n),smul_zero]

include g h

theorem peak_shift (hc : d.StringCenter a b) (hu : F.T.Weight b u) :
    localAd ((αr).plus.u 1) (Sh u) = localAd ((αr).minus.u 1) (Up u) := by
  let l := (αr).plus.u 1
  let r := (αr).minus.u 1
  have hl : localAd l (Up u) = Up u := by
    apply (αr).plus.fixed_of_terms
    intro n hn
    exact g.outside ((αr).plus.term_weight (g.up_weight h hc hu) n)
      (by rw [add_pair,smul_pair,hc.degree g.root,g.two];omega)
  have he : (αr).n = l*r*l := (αr).representative
  rw [g.shifted_at h hc hu,← localAd_mul,he]
  rw [← mul_assoc,← mul_assoc,show l*l = 1 by
    have hi : l⁻¹ = l := (αr).plus.involution 1
    rw [← hi,mul_inv_eq_one.mpr hi],one_mul,localAd_mul,hl]

theorem top_shift_center (hc : d.StringCenter a b) (hu : F.T.Weight b u) :
    Top (Sh u) = Up u := by
  have hs := g.shifted_weight h hc hu
  have hu' := g.up_weight h hc hu
  have he := congrArg (d.weightProj (a+b)) (peak_shift g h hc hu)
  have hr := root_path_weight g (αr) hs (by rw [sub_pair,hc.perp,g.two];decide) 1
  have hw : F.T.Weight (a+b) (Top (Sh u)) := by
    rw [hr.2]
    have hx := (αr).plus.term_weight hs 2
    rwa [show b-a+((2:ℕ):ℤ) • a = a+b by
      rw [show ((2:ℕ):ℤ) = 1+1 from rfl,add_smul,one_smul]; abel] at hx
  have h₁ : a+b ≠ b-a := by
    intro he
    have hm := congrArg (fun x => Lattice.pair x (d.coroot a)) he
    rw [hc.degree g.root,sub_pair,hc.perp,g.two] at hm
    contradiction
  have h₂ : a+b ≠ a+(b-a) := by
    intro he
    exact g.ne (sub_eq_self.mp (add_left_cancel he).symm)
  rw [hr.1,one_pow,one_smul,one_smul,map_add,map_add,d.weightProj_other h₁ hs,
    d.weightProj_other h₂ ((αr).plus.vector_weight.ad hs),zero_add,zero_add,
    d.weightProj_same hw,peak_project _ (neg_ne_zero.mpr g.ne) hu'] at he
  exact he

theorem top_shift (hu : u ∈ d.flatSpace a) : Top (Sh u) = Up u := by
  apply flat_induction hu
  · intro b x hx
    by_cases hc : d.StringCenter a b
    · exact top_shift_center g h hc hx.weight
    rw [g.unchanged h hc hx.weight,g.up_zero h hc hx.weight,
      (root_path_weight g (αr) hx.weight (by rw [hx.perp];decide) 0).2]
    exact g.outside ((αr).plus.term_weight hx.weight 2)
      (by rw [add_pair,hx.perp,smul_pair,g.two];decide)
  · rw [map_zero,map_zero,map_zero]
  · intro x y hx hy
    rw [map_add,map_add,map_add,hx,hy]
  intro k x hx
  rw [map_smul,map_smul,map_smul,hx]


end PhaseTwo.Rep
