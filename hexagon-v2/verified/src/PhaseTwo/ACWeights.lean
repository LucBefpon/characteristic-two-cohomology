import PhaseTwo.ACSaturation

/-!
# Fundamental weights up to a common odd multiple

A left inverse modulo two lifts to an integral pairing matrix with odd
determinant. Its adjugate produces actual characters in the given lattice.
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


structure OddWeights (d : F.Data) where
  r : ℕ
  weight : Node d → F.P
  pair : ∀ i j, Lattice.pair (weight i) (d.coroot j.val) =
    if i = j then (↑(2*r+1 : ℕ) : ℤ) else 0

section
omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]

theorem lifted_rows (h : SimpleIndependent d) :
    ∃ l : Node d → F.P, ∀ i j : Node d,
      (Lattice.pair (l i) (d.coroot j.val) : ZMod 2) = if i = j then 1 else 0 := by
  let v := fun i : Node d => OrbitLattice.reduce (d.coroot i.val)
  let f := Fintype.linearCombination (ZMod 2) v
  have hin : f.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.mp h c hc)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hin
  have hgv (j : Node d) : g (v j) = Pi.single j 1 := by
    have hj : f (Pi.single j 1) = v j := by
      rw [Fintype.linearCombination_apply, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same,one_smul]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi,zero_smul]
      · exact fun hh => (hh (Finset.mem_univ j)).elim
    rw [← hj,← LinearMap.comp_apply,hg,LinearMap.id_apply]
  let l : Node d → F.P := fun i k => (g (Pi.single k 1) i).val
  refine ⟨l,?_⟩
  intro i j
  have hx : v j = ∑ k, v j k • (Pi.single k 1 : Fin F.rank → ZMod 2) := by
    funext z
    rw [Finset.sum_apply,Finset.sum_eq_single z]
    · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    · intro y _ hy
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm hy),smul_zero]
    · exact fun hh => (hh (Finset.mem_univ z)).elim
  have hg' := congrFun (hgv j) i
  conv_lhs at hg' => rw [hx,map_sum]
  rw [Finset.sum_apply,Pi.single_apply] at hg'
  rw [Lattice.pair,Int.cast_sum]
  refine (Finset.sum_congr rfl ?_).trans hg'
  intro k _
  rw [Int.cast_mul,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  dsimp only [v,OrbitLattice.reduce,l]
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem oddWeights_of_independent (h : SimpleIndependent d) : Nonempty (OddWeights d) := by
  obtain ⟨l,hl⟩ := lifted_rows h
  let M : Matrix (Node d) (Node d) ℤ := Matrix.of fun i j =>
    Lattice.pair (l i) (d.coroot j.val)
  let f := Int.castRingHom (ZMod 2)
  have hM : f.mapMatrix M = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hl i j
  have hdet : (M.det : ZMod 2) = 1 := by
    change f M.det = 1
    rw [f.map_det,hM,Matrix.det_one]
  have hs : (M.det ^ 2 : ℤ) % 2 = 1 := by
    have hh : ¬ (2:ℤ) ∣ M.det^2 := by
      intro he
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (M.det^2) 2).mpr he
      rw [Int.cast_pow,hdet,one_pow] at h0
      exact one_ne_zero h0
    omega
  let r := (M.det ^ 2).toNat / 2
  have he : (↑(2*r+1 : ℕ) : ℤ) = M.det ^ 2 := by
    have := sq_nonneg M.det
    unfold r
    omega
  let b : Node d → F.P := fun i => M.det • ∑ k, M.adjugate i k • l k
  refine ⟨⟨r,b,?_⟩⟩
  intro i j
  change Lattice.pair (M.det • _) _ = _
  rw [smul_pair,sum_pair,he]
  have hm := congrArg (fun T : Matrix (Node d) (Node d) ℤ => T i j) M.adjugate_mul
  change (M.adjugate * M) i j = (M.det • (1 : Matrix (Node d) (Node d) ℤ)) i j at hm
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hm
  simp only [smul_pair]
  change M.det * (∑ k, M.adjugate i k * M k j) = _
  rw [hm]
  split <;> ring

theorem OddWeights.saturated (w : OddWeights d) : SimpleSaturated d := by
  intro u y hu i
  have h := congrArg (Lattice.pair (w.weight i)) hu
  rw [pair_coSum,pair_smul,Finset.sum_eq_single i] at h
  · rw [w.pair,ite_eq_left rfl] at h
    refine ⟨Lattice.pair (w.weight i) y - u i * w.r,?_⟩
    push_cast at h
    linarith
  · intro j _ hj
    rw [w.pair,ite_eq_right (Ne.symm hj),mul_zero]
  · exact fun hh => (hh (Finset.mem_univ i)).elim

theorem oddWeights_iff_independent :
    Nonempty (OddWeights d) ↔ SimpleIndependent d :=
  ⟨fun ⟨w⟩ => independent_of_saturated w.saturated,oddWeights_of_independent⟩

theorem oddWeights_iff_saturated :
    Nonempty (OddWeights d) ↔ SimpleSaturated d :=
  ⟨fun ⟨w⟩ => w.saturated,fun h => oddWeights_of_independent (independent_of_saturated h)⟩

theorem OddWeights.pair_sum (w : OddWeights d) (u : Node d → ℤ) (j : Node d) :
    Lattice.pair (∑ i, u i • w.weight i) (d.coroot j.val) =
      u j * (↑(2*w.r+1 : ℕ) : ℤ) := by
  rw [sum_pair,Finset.sum_eq_single j]
  · rw [smul_pair,w.pair,ite_eq_left rfl]
  · intro i _ hi
    rw [smul_pair,w.pair,ite_eq_right hi,mul_zero]
  · exact fun hh => (hh (Finset.mem_univ j)).elim

theorem OddWeights.pair_coSum (w : OddWeights d) (u : Node d → ℤ) (j : Node d) :
    Lattice.pair (w.weight j) (coSum d u) = u j * (↑(2*w.r+1 : ℕ) : ℤ) := by
  rw [AC.pair_coSum,Finset.sum_eq_single j]
  · rw [w.pair,ite_eq_left rfl]
  · intro i _ hi
    rw [w.pair,ite_eq_right (Ne.symm hi),mul_zero]
  · exact fun hh => (hh (Finset.mem_univ j)).elim

end

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem OddWeights.oddCoroots (w : OddWeights d) (hs : d.RootSupport) (hd : d.NoDouble) :
    OddCoroots d := by
  intro a ha
  suffices h : ∀ (n : ℕ) (x : F.P), x ∈ d.roots → d.height x ≤ n →
      ∃ b, Odd (Lattice.pair b (d.coroot x)) from h (d.height a).toNat a ha (by omega)
  intro n
  induction n with
  | zero =>
    intro x hx hn
    have := hs.positive x hx
    omega
  | succ n ih =>
    intro x hx hn
    by_cases hsx : x ∈ simpleRoots d.roots
    · let i : Node d := ⟨x,hsx⟩
      refine ⟨w.weight i,?_⟩
      change Odd (Lattice.pair (w.weight i) (d.coroot i.val))
      rw [w.pair,ite_eq_left rfl,Int.odd_iff]
      omega
    obtain ⟨b,hb,hr,hlt⟩ := LeviCheck.Position.shorter hs hd hx hsx
    obtain ⟨y,hy⟩ := ih _ hr (by omega)
    refine ⟨d.rootReflection b y,?_⟩
    rw [pair_coroot_reflection (mem_simpleRoots.mp hb).1 hx hr] at hy
    rw [reflection_apply,sub_pair,smul_pair,mul_comm]
    exact hy

end
end CharTwo.PhaseTwo.AC
