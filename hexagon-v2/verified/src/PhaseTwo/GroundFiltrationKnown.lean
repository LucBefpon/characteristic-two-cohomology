import PhaseTwo.GroundFiltrationKernels

/-! # Finite geometric good filtrations with their multiplicities -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open HeightField HeightKernel UpperField FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    {G : AffineGroup K A} {H : AffineGroup K B}
    (redH : H.Reductive) (ι : H.Hom G) (red : G.Reductive)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
open LeviCheck ABDegree
variable [IsAlgClosed K]


variable {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {F : G.Flag} {d : F.Data} {V : G.Representation M} {Z : G.Representation N}
    {Q : Submodule K N} {c : F.P → ℕ}

structure Known (red : G.Reductive) (d : F.Data) (V : G.Representation M)
    (P : Submodule K M) (c : F.P → ℕ) : Prop where
  good : FiniteGood d V P (G.separating_of_smooth red.smooth)
  count : ∀ μ, HeightKernel.multiplicity d V P μ = c μ

variable {red}

theorem Known.preimage (h : Known red d Z Q c) (f : M ≃ₗ[K] N)
    (hf : ∀ g x, f (V.onPoints g x) = Z.onPoints g (f x)) :
    Known red d V (Q.comap f.toLinearMap) c := by
  constructor
  · obtain ⟨J,_,_,n,hn⟩ := h.good
    have hh := stage_series J n
    rw [hn] at hh
    exact (hh.preimage f.toLinearMap f.injective hf (fun x _ => f.surjective x)).finiteGood red
  intro μ
  have he := multiplicity_image (V := V) (Z := Z) (f := f.toLinearMap) hf f.injective d
    (Q.comap f.toLinearMap) μ
  rw [Submodule.map_comap_eq_of_surjective f.surjective] at he
  exact he.trans (h.count μ)

omit [IsAlgClosed K] in
theorem bar_preimage (G : AffineGroup K A) (q : ℕ) :
    (piece G q).comap (Untwist.equiv G.barExt).toLinearMap = Untwist.sub (G.Hq q) := by
  apply Submodule.ext
  intro x
  exact G.barExt_mem_iff q x.val

variable (red)

theorem ext_known (d : F.Data) (q : ℕ) :
    Known red d (G.extUntwist red.smooth).rep (piece G q) (targetCount d q) := by
  let := finite_piece red q
  obtain ⟨J,_⟩ := (Direct.at_flag d red).ext_good
  exact ⟨(retract_ext red q).finiteGood red (algebra_sub J).some,target_count red d q⟩

theorem tate_known (d : F.Data) (q : ℕ) :
    Known red d (G.tateUntwist red.smooth).rep (ABDegree.tatePiece red q) (targetCount d q) := by
  let := finite_tatePiece red q
  obtain ⟨J,_⟩ := (Direct.at_flag d red).tate_good
  exact ⟨(retract_tate red q).finiteGood red (algebra_sub J).some,tate_target red d q⟩

theorem bar_known (d : F.Data) (q : ℕ) :
    Known red d (G.cupUntwist red.smooth).rep (Untwist.sub (G.Hq q)) (targetCount d q) := by
  rw [← bar_preimage]
  apply (ext_known red d q).preimage (Untwist.equiv G.barExt).toLinearEquiv
  intro g x
  have he : (G.cupUntwist red.smooth).Equivariant (G.extUntwist red.smooth)
      (Untwist.equiv G.barExt).toAlgHom := (G.untwistBar red.smooth).backward
  rw [AlgebraAction.act_rep,AlgebraAction.act_rep]
  exact (AlgebraAction.Equivariant.on_act he _ _).symm

end
end PhaseTwo.GroundFiltration
