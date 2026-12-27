import PhaseTwo.ResidualRootNormalizer

/-!
# The two Borel inclusions

A root parameter of the fixed group has a unique ambient fixed weight,
because the inverted torus acts trivially and the two tori cover T.
The root groups generate each unipotent radical.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] 
    [CommRing A] [Algebra K A] 
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B} {ι : M.Hom G}
    {hs : Function.Surjective π} {D : M.Flag} {dM : D.Data}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}

variable [IsAlgClosed K]

def FixedBase.pushParameter (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {a : F.P} (hw : w a = a) (z : D.Parameter (u a)) : F.Parameter a where
  u x := ι.point (z.u x)
  zero := by rw [z.zero,map_one]
  add x y := by rw [z.add,map_mul]
  regular c := z.regular (ι.pull c)
  scales t x := by
    obtain ⟨q,c,he⟩ := p.product h (show F.T.τ t ∈ F.T.τ.range from ⟨t,rfl⟩)
    have ht : t = pullPoints K u q * pullPoints K π c := by
      apply F.T.injective
      rw [map_mul,he,subtorus_at,subtorus_at]
    have hs' : π a = 0 := (h.kernel _).mpr hw
    have hc : character a t = character (u a) q := by
      rw [ht,character_mul,character_pull,character_pull,hs',character_zero,mul_one]
    have hcomm := swap (subtorus F.T hs) (((e.image _).mp ⟨z.u x,rfl⟩).1)
      (show (subtorus F.T hs).τ c ∈ (subtorus F.T hs).τ.range from ⟨c,rfl⟩)
    rw [he,mul_inv_rev,mul_assoc _ _ (ι.point _),hcomm,← mul_assoc,← mul_assoc,
      mul_inv_cancel_right,subtorus_at,← b.placement q,← map_inv,← map_mul,← map_mul,
      z.scales,hc]

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem FixedBase.upper_map (red : G.Reductive) (redM : M.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {x : M.Point K} (hx : x ∈ D.U) : ι.point x ∈ F.U := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let z := (dM.orderSectionData redM).parameters
  rw [(d.radicals red).1]
  let H := (F.T.rising d.twiceRho).toSubmonoid.comap (ι.point (R := K))
  change x ∈ H
  refine (Submonoid.closure_le.mpr ?_ : _ ≤ H) (z.upper hx)
  rintro _ ⟨a,ha,t,rfl⟩
  obtain ⟨c,hc,hf,rfl⟩ := (b.positive _).mp ha
  exact ((b.pushParameter h p e hf (z.root _ ha).plus).contracted _
    (rank.support.positive _ hc) t).rising

theorem FixedBase.positive_map (red : G.Reductive) (redM : M.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {x : M.Point K} (hx : x ∈ D.plus) : ι.point x ∈ F.plus := by
  rw [(dM.halves redM).1] at hx
  obtain ⟨_,⟨t,rfl⟩,y,hy,rfl⟩ := D.T.half_mem.mp hx
  have hy' : y ∈ D.U := by rw [(dM.radicals redM).1]; exact hy
  rw [map_mul,b.placement t]
  exact F.plus.mul_mem (F.torus_plus ⟨_,rfl⟩) (b.upper_map red redM h p e hy').1

theorem FixedBase.lower_map (red : G.Reductive) (redM : M.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {x : M.Point K} (hx : x ∈ D.Uminus) : ι.point x ∈ F.Uminus := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let z := (dM.orderSectionData redM).parameters
  rw [(d.radicals red).2]
  let H := (F.T.rising (-d.twiceRho)).toSubmonoid.comap (ι.point (R := K))
  change x ∈ H
  refine (Submonoid.closure_le.mpr ?_ : _ ≤ H) (z.lower hx)
  rintro _ ⟨a,ha,t,rfl⟩
  obtain ⟨c,hc,hf,rfl⟩ := (b.positive _).mp ha
  have hh : 0 < Lattice.pair (-c) (-d.twiceRho) := by
    rw [neg_pair,pair_neg,neg_neg]
    exact rank.support.positive _ hc
  have hz : ∀ y : D.Parameter (u (-c)), ι.point (y.u t) ∈ F.T.rising (-d.twiceRho) :=
    fun y => ((b.pushParameter h p e (a := -c) (by rw [map_neg,hf]) y).contracted _ hh t).rising
  rw [map_neg] at hz
  exact hz (z.root _ ha).minus

theorem FixedBase.negative_map (red : G.Reductive) (redM : M.Reductive)
    (h : Anti F w n hs) (p : Plus F w n hu)
    (e : FixedEmbedding F n hs ι) (b : FixedBase d w ι dM u)
    {x : M.Point K} (hx : x ∈ D.minus) : ι.point x ∈ F.minus := by
  rw [(dM.halves redM).2] at hx
  obtain ⟨_,⟨t,rfl⟩,y,hy,rfl⟩ := D.T.half_mem.mp hx
  have hy' : y ∈ D.Uminus := by rw [(dM.radicals redM).2]; exact hy
  rw [map_mul,b.placement t]
  exact F.minus.mul_mem (F.torus_minus ⟨_,rfl⟩) (b.lower_map red redM h p e hy').1

end
end PhaseTwo.Residual

