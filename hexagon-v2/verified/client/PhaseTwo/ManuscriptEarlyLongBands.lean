import PhaseTwo.ManuscriptEarlyLongFrame

/-! # Support of vectors and brackets in the root decomposition -/

namespace PhaseTwo.Manuscript.Long
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions PhaseTwo.Rep PhaseTwo.Residual PhaseTwo.Manuscript.Orbit
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A B : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B}

variable (r : Frame G M)

variable {p q : r.F.P → Prop} {x y : G.lie} {a b : r.F.P}
    {U : Submodule K G.lie}

def Frame.band (p : r.F.P → Prop) : Submodule K G.lie where
  carrier := {x | ∀ a, ¬p a → r.d.weightProj a x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro u v hu hv a ha
    rw [map_add,hu a ha,hv a ha,zero_add]
  smul_mem' := by
    intro z u hu a ha
    rw [map_smul,hu a ha,smul_zero]

theorem Frame.in_band (ha : p a) (hx : r.F.T.Weight a x) : x ∈ r.band p :=
  fun _ hb => r.d.weightProj_other (fun h => hb (h.symm ▸ ha)) hx

theorem Frame.test (h : ∀ a, p a → ∀ x, r.F.T.Weight a x → x ≠ 0 → x ∈ U) :
    r.band p ≤ U := by
  intro x hx
  apply r.d.weightProj_induction U
  intro a
  by_cases ha : r.d.weightProj a x = 0
  · rw [ha]
    exact U.zero_mem
  exact h a (Classical.byContradiction fun h => ha (hx a h)) _ (r.d.weightProj_weight a x) ha

theorem Frame.band_ad (hx : x ∈ r.band p) (hy : y ∈ r.band q)
    (h : ∀ a, p a → ∀ b, q b → ∀ x y, r.F.T.Weight a x → r.F.T.Weight b y →
      x ≠ 0 → y ≠ 0 → G.model.ad x y ∈ U) : G.model.ad x y ∈ U := by
  change y ∈ U.comap (G.model.ad x)
  refine r.test (fun b hb v hv hv' => ?_) hy
  rw [Submodule.mem_comap,G.model.ad_symm]
  change x ∈ U.comap (G.model.ad v)
  refine r.test (fun a ha u hu hu' => ?_) hx
  rw [Submodule.mem_comap,G.model.ad_symm]
  exact h _ ha _ hb _ _ hu hv hu' hv'

theorem Frame.band_square (hx : x ∈ r.band p)
    (hb : ∀ x ∈ r.band p, ∀ y ∈ r.band p, G.model.ad x y ∈ U)
    (hs : ∀ a, p a → ∀ x, r.F.T.Weight a x → x ≠ 0 → G.rsq x ∈ U) :
    G.rsq x ∈ U := by
  let Z : Submodule K G.lie :=
    { carrier := {u | u ∈ r.band p ∧ G.rsq u ∈ U}
      zero_mem' := ⟨Submodule.zero_mem _,by rw [G.local_rsq_zero];exact U.zero_mem⟩
      add_mem' := by
        intro u v hu hv
        refine ⟨Submodule.add_mem _ hu.1 hv.1,?_⟩
        rw [lie_square_sum]
        exact U.add_mem (U.add_mem hu.2 hv.2) (hb _ hu.1 _ hv.1)
      smul_mem' := by
        intro z u hu
        refine ⟨Submodule.smul_mem _ _ hu.1,?_⟩
        rw [lie_square_smul]
        exact U.smul_mem _ hu.2 }
  have hu : r.band p ≤ Z :=
    r.test fun a ha v hv hn => ⟨r.in_band ha hv, hs a ha _ hv hn⟩
  exact (hu hx).2

omit [Algebra.FiniteType K A] in
theorem Frame.signed_of (ha : a ≠ 0) (hx : r.F.T.Weight a x) (hn : x ≠ 0) :
    a ∈ r.d.signedRoots := (r.d.mem_signedRoots _).mpr (r.spaces.support _ ha _ hn hx)

omit [Algebra.FiniteType K A] in
theorem Frame.same_line (ha : a ≠ 0) (hx : r.F.T.Weight a x) (hn : x ≠ 0)
    (hy : r.F.T.Weight a y) : ∃ c : K, y = c • x := r.spaces.multiple ha hx hn hy

end
end PhaseTwo.Manuscript.Long
