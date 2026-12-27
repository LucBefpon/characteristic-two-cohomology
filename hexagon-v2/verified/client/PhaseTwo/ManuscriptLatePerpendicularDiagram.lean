import PhaseTwo.ManuscriptLatePerpendicularWeights
import PhaseTwo.RepDescent

/-! # Theorem 12.6, deleting the moving node

A positive root whose coroot pairs to one with a single simple root
and zero with all others gives the desired sign condition. The Cartan
matrix of the fixed group is the corresponding principal submatrix.
-/
namespace PhaseTwo.ManuscriptLate.Perpendicular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.Residual PhaseTwo.Rep PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1020000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B} {ι : M.Hom G}
    {F : G.Flag} {D : M.Flag} {d : F.Data} {e : D.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}
    [IsAlgClosed K]
open CharTwo.DegreeTable
variable {r k : ℕ} {R : CartanSystem r} {S : CartanSystem k}
open CharTwo.Extension.FaceData

structure Slice (R : CartanSystem r) (S : CartanSystem k) where
  a : Fin r → ℤ
  j : Fin r
  pos : a ∈ R.posRoots
  pair : ∀ i, cartanPair R.C (unitVec i) (R.coroot a) = if i = j then 1 else 0
  f : Fin k → Fin r
  inj : ∀ i l, f i = f l → i = l
  image : ∀ i, i ≠ j ↔ ∃ l, f l = i
  entries : ∀ i l, R.C (f i) (f l) = S.C i l

theorem sign (hr : d.RootSupport) {a : F.P} (ha : a ∈ d.roots)
    (hp : ∀ i : Node d, 0 ≤ Lattice.pair i.val (d.coroot a)) :
    ∀ x ∈ d.roots, reflEquiv d a ha x = x ∨ -reflEquiv d a ha x ∈ d.roots := by
  have h (x : F.P) (hx : x ∈ d.roots) : 0 ≤ Lattice.pair x (d.coroot a) :=
    root_induction hr.positive (fun b => 0 ≤ Lattice.pair b (d.coroot a)) (zero_pair _).ge
      (fun _ _ h₁ h₂ => by rw [add_pair]; exact add_nonneg h₁ h₂)
      (fun y hy => hp ⟨y,hy⟩) x hx
  intro x hx
  rcases hr.signed a ha x hx with hx'|hx'
  · have hh := h _ hx'
    have ht := h _ hx
    rw [d.reflection_apply,sub_pair,smul_pair,(d.reflection _ ha).1] at hh
    exact Or.inl (by rw [refl_apply,show Lattice.pair x (d.coroot a) = 0 by omega,zero_smul,sub_zero])
  exact Or.inr hx'

theorem diagram (h : Anti F w n hs) (p : Plus F w n hu)
    (z : FixedEmbedding F n hs ι) (b : FixedBase d w ι e u)
    (hp : d.PositiveHeights) (hsign : ∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots)
    (ht : HasType d R) (q : Slice R S)
    (hf : ∀ i : Node d, w i.val = i.val ↔ i ≠ ht.simpleEquiv q.j) :
    Nonempty (HasType e S) := by
  have hm (i : Fin k) : w (ht.simple (q.f i)) = ht.simple (q.f i) :=
    (hf _).mpr (fun he => ((q.image _).mpr ⟨i,rfl⟩) (ht.simpleEquiv.injective he))
  let g : Fin k → Node e := fun i =>
    ⟨u (ht.simple (q.f i)),(b.simple p hp hsign (hm i)).mpr (ht.simple_mem_simpleRoots _)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j hij => q.inj _ _ (ht.simpleEquiv.injective (Subtype.ext
      (p.inj_fixed (hm i) (hm j) (congrArg Subtype.val hij)))),fun j => ?_⟩
    obtain ⟨a,_,ha,hj⟩ := (b.positive _).mp (node_root j)
    have hs : a ∈ simpleRoots d.roots := (b.simple p hp hsign ha).mp (hj.symm ▸ j.property)
    obtain ⟨x,hx⟩ := ht.simpleEquiv.surjective ⟨a,hs⟩
    have hx' : x ≠ q.j := fun he => (hf ⟨a,hs⟩).mp ha (hx.symm.trans (congrArg _ he))
    obtain ⟨i,rfl⟩ := (q.image _).mp hx'
    refine ⟨i,Subtype.ext ?_⟩
    change u (ht.simpleEquiv _).val = _
    rw [hx]
    exact hj
  refine ⟨⟨Equiv.ofBijective g hg,fun i j => ?_⟩⟩
  exact (b.pair h p z (ht.simple_mem_roots _) (hm j) _).symm.trans
    ((ht.cartan _ _).trans (q.entries i j))

end
end PhaseTwo.ManuscriptLate.Perpendicular
