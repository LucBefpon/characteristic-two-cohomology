import PhaseTwo.ManuscriptLateLengths

/-! # Theorem 12.6, the toral quadratic in simple coroot coordinates

Writing the quadratic as the diagonal of a bilinear map also gives its
representative in the symmetric algebra.
-/
namespace PhaseTwo.ManuscriptLate.Metric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions PhaseTwo.Span MvPolynomial
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Pairing (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] K

def cross (D : Pairing K V) : Pairing K V := D + D.flip

theorem cross_apply (D : Pairing K V) (x y : V) : cross D x y = D x y + D y x := rfl

theorem cross_swap (D : Pairing K V) (x y : V) : cross D x y = cross D y x :=
  add_comm _ _

theorem diagonal_add (D : Pairing K V) (x y : V) :
    D (x+y) (x+y) = D x x + D y y + cross D x y := by
  simp only [map_add,LinearMap.add_apply,cross_apply]
  abel

theorem diagonal_smul (D : Pairing K V) (a : K) (x : V) :
    D (a • x) (a • x) = a^2 * D x x := by
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]

variable {A : Type} [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P}

omit [IsAlgClosed K] in
theorem diagonal_poly (D : Pairing K G.lie) :
    ∃ q : G.Q, q.IsHomogeneous 2 ∧ ∀ x : G.lie, G.model.atVector x q = D x x := by
  refine ⟨∑ i, X i * G.model.linear (D (G.model.basis i)),?_,?_⟩
  · apply IsHomogeneous.sum
    intro i _
    refine (isHomogeneous_X K i).mul (show (G.model.linear _).IsHomogeneous 1 from ?_)
    unfold Restricted.linear
    apply IsHomogeneous.sum
    intro j _
    exact (isHomogeneous_X K j).mul (isHomogeneous_C _ _)
  intro x
  simpa only [map_sum,map_mul,Restricted.atVector_X,Restricted.atVector_linear,
    map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using
    congrArg (fun v => D v x) (G.model.basis.sum_repr x)

def dual (red : G.Reductive) (hs : nullSpan G = ⊤) (i : Node d) : G.lie →ₗ[K] K :=
  F.T.dChar ((profile_onto red hs d (Pi.single i 1)).choose)

theorem dual_apply (red : G.Reductive) (hs : nullSpan G = ⊤)
    (p : d.RootGroups) (i j : Node d) :
    dual red hs i (rootAt p j).corootTangent = if i = j then 1 else 0 := by
  let x := (profile_onto red hs d (Pi.single i 1)).choose
  have he : profile d x = Pi.single i 1 := (profile_onto red hs d (Pi.single i 1)).choose_spec
  have hj := congrFun he j
  change (Lattice.pair x (d.coroot j.val) : ZMod 2) = _ at hj
  rw [dual,Root.coroot_pair]
  by_cases h : i = j
  · subst j
    rw [Pi.single_eq_same,← Int.cast_one (R := ZMod 2),← sub_eq_zero,
      ← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
    rw [ite_eq_left rfl,← Int.cast_one (R := K),← sub_eq_zero,← Int.cast_sub,
      CharP.intCast_eq_zero_iff K 2]
    exact hj
  rw [Pi.single_eq_of_ne (Ne.symm h),ZMod.intCast_zmod_eq_zero_iff_dvd] at hj
  rw [ite_eq_right h,CharP.intCast_eq_zero_iff K 2]
  exact hj

def Scale.upper (s : Scale d) (i j : Node d) : K :=
  if i = j then s.c i.val else
    if Fintype.equivFin (Node d) i < Fintype.equivFin (Node d) j
    then s.c i.val * (cartan d i j : K) else 0

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Scale.upper_add (s : Scale d) (i j : Node d) :
    s.upper i j + s.upper j i = s.c i.val * (cartan d i j : K) := by
  by_cases h : i = j
  · subst j
    rw [CharTwo.add_self_eq_zero,cartan_diag,Int.cast_ofNat,CharTwo.two_eq_zero,mul_zero]
  have hn := (Fintype.equivFin (Node d)).injective.ne h
  unfold upper
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · rw [ite_eq_left hlt,ite_eq_right hlt.not_gt,add_zero]
  rw [ite_eq_right hgt.not_gt,ite_eq_left hgt,zero_add]
  exact s.balance (node_root j) (node_root i)

def Scale.toral (s : Scale d) (red : G.Reductive) (hs : nullSpan G = ⊤) :
    Pairing K G.lie :=
  ∑ i : Node d, ∑ j : Node d, s.upper i j • (dual red hs i).smulRight (dual red hs j)

theorem Scale.toral_apply (s : Scale d) (red : G.Reductive) (hs : nullSpan G = ⊤)
    (p : d.RootGroups) (i j : Node d) :
    s.toral red hs (rootAt p i).corootTangent (rootAt p j).corootTangent = s.upper i j := by
  simp [toral,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    dual_apply,ite_smul]

theorem toral_ext (red : G.Reductive) (hs : nullSpan G = ⊤) (p : d.RootGroups)
    {f g : G.lie →ₗ[K] K}
    (he : ∀ i : Node d, f (rootAt p i).corootTangent = g (rootAt p i).corootTangent)
    {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) : f v = g v := by
  obtain ⟨u,hu⟩ := torus_span red p (show v ∈ involutionTangent G by
    rw [whole red,hs]; exact Submodule.mem_top) hv
  rw [hu,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,he i]

theorem Scale.simple_polar (s : Scale d) (red : G.Reductive) (hs : nullSpan G = ⊤)
    (p : d.RootGroups) (i : Node d) {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) :
    cross (s.toral red hs) (rootAt p i).corootTangent v = s.c i.val * F.T.dChar i.val v := by
  apply toral_ext red hs p (g := s.c i.val • F.T.dChar i.val) _ hv
  intro j
  rw [cross_apply,s.toral_apply,s.toral_apply,s.upper_add,LinearMap.smul_apply,
    Root.coroot_pair,smul_eq_mul]
  rfl

theorem Scale.toral_polar (s : Scale d) (red : G.Reductive) (hs : nullSpan G = ⊤)
    (p : d.RootGroups) (ha : a ∈ d.roots) {v : G.lie} (hv : v ∈ subgroupLie F.T.τ.range) :
    cross (s.toral red hs) (p.root a ha).corootTangent v = s.c a * F.T.dChar a v := by
  apply toral_ext red hs p (g := s.c a • F.T.dChar a) _ hv
  intro j
  rw [cross_swap,s.simple_polar red hs p j (Root.coroot_mem _),Root.coroot_pair,
    LinearMap.smul_apply,Root.coroot_pair,smul_eq_mul]
  exact s.balance (node_root j) ha

theorem Scale.simple_value (s : Scale d) (red : G.Reductive) (hs : nullSpan G = ⊤)
    (p : d.RootGroups) (i : Node d) :
    s.toral red hs (rootAt p i).corootTangent (rootAt p i).corootTangent = s.c i.val := by
  rw [s.toral_apply,upper,ite_eq_left rfl]

end
end PhaseTwo.ManuscriptLate.Metric
