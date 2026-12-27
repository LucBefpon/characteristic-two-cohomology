import PhaseTwo.RepRootSingle

/-!
# A string in a singleton direction cannot end at a middle root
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


include g
omit [CharP K 2] [Algebra.FiniteType K A] in
theorem center_multiple (hc : c ∈ d.roots) (hs : ¬d.StringCenter a c)
    (n : ℕ) : ¬d.StringCenter a ((n : ℤ) • c) := by
  intro hz
  by_cases hn : n = 0
  · exact hz.ne (by rw [hn,Nat.cast_zero,zero_smul])
  by_cases hn' : n = 1
  · exact hs (by simpa only [hn',Nat.cast_one,one_smul] using hz)
  have hneg := ((d.mem_signedRoots _).mp (hz.signed g)).resolve_left
    (g.reduced.multiple hc n (by omega))
  have hp := g.support.positive _ hneg
  have hq := g.support.positive _ hc
  rw [height,neg_pair,smul_pair] at hp
  exact (not_lt.mpr (neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg n) hq.le))) hp

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem center_previous {u v : F.P} (hu : u ∈ d.signedRoots)
    (hp : Lattice.pair v (d.coroot a) = 0)
    (hz : d.StringCenter a (u+v))
    (he : Lattice.pair u (d.coroot (a+(u+v))) = 1) (hv : v ≠ 0) :
    d.StringCenter a v := by
  have hh := g.support.signed.reflect hz.top hu
  have hf : d.rootReflection (a+(u+v)) u = -(a+v) := by
    rw [reflection_apply,he,one_smul]
    abel
  rw [hf] at hh
  exact ⟨hv,hp,g.from_signed (by simpa only [neg_neg] using signed_neg hh)
    (by rw [add_pair,g.two,hp];decide)⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem single_string (hb : b ∈ d.signedRoots) (hc : c ∈ d.roots)
    (hp : Lattice.pair b (d.coroot a) = 0) (hq : Lattice.pair c (d.coroot a) = 0)
    (hs : ¬d.StringCenter a b) (ht : ¬d.StringCenter a c)
    (n : ℕ) : ¬d.StringCenter a (b+(n:ℤ) • c) := by
  have hc' := (d.mem_signedRoots _).mpr (Or.inl hc)
  have h₁ : ¬d.StringCenter a (b+c) := by
    intro h
    rcases h.components g hb hc' hp hq with h|h
    · exact hs h.1
    exact ht h.2
  by_cases hn : n = 0
  · simpa only [hn,Nat.cast_zero,zero_smul,add_zero] using hs
  by_cases hn' : n = 1
  · simpa only [hn',Nat.cast_one,one_smul] using h₁
  intro h
  let r := d.coroot (a+(b+(n:ℤ) • c))
  have eq : Lattice.pair b r + (n:ℤ)*Lattice.pair c r = 1 := by
    have he := (d.reflection _ h.top).1
    rw [add_pair,h.pair_left g,add_pair,smul_pair] at he
    unfold r
    omega
  have he : -1 ≤ Lattice.pair b r ∧ Lattice.pair b r ≤ 1 := h.small g hb hp
  by_cases he' : Lattice.pair c r = 0
  · apply center_multiple g hc ht n
    apply center_previous g hb (by rw [smul_pair,hq,mul_zero]) h
    · change Lattice.pair b r = 1
      rwa [he',mul_zero,add_zero] at eq
    exact smul_ne_zero (by omega : (n:ℤ) ≠ 0) ((d.positive _).mp hc).1
  have hj : -1 ≤ Lattice.pair c r ∧ Lattice.pair c r ≤ 1 := h.small g hc' hq
  have hk : Lattice.pair c r = 1 := by
    by_contra hh
    rw [show Lattice.pair c r = -1 by omega,mul_neg_one] at eq
    omega
  rw [hk,mul_one] at eq
  have hn₂ : n = 2 := by omega
  have h₂ : b + (n:ℤ) • c = c + (b+c) := by
    rw [hn₂,show ((2:ℕ):ℤ) = 1+1 from rfl,add_smul,one_smul,add_left_comm]
  unfold r at hk
  rw [h₂] at h hk
  apply h₁
  apply center_previous g hc' (by rw [add_pair,hp,hq,zero_add]) h hk
  intro he₀
  rw [he₀,add_zero] at h
  exact ht h


end PhaseTwo.Rep
