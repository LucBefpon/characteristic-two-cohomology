import PhaseTwo.ABDegreeExact

/-! # Degreewise restriction from compatible projectors -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


variable {N : Type} [AddCommGroup N] [Module K N] {W : L.Representation N}
    {D : Submodule K N} {e : M →ₗ[K] M} {e' : N →ₗ[K] N} {p : M →ₗ[K] N}

omit [IsAlgClosed K] in
theorem retracts_kernel (r : Retracts V e S ⊤) (h : ∀ x, p (e x) = e' (p x)) :
    Retracts V e (S ⊓ LinearMap.ker p) (LinearMap.ker p) := by
  refine ⟨inf_le_right,fun x hx => ⟨r.mem x trivial,?_⟩,fun x hx => r.fixes x hx.1,
    r.idem,r.act⟩
  change p (e x) = 0
  rw [h,LinearMap.mem_ker.mp hx,map_zero]

omit [IsAlgClosed K] in
theorem onto_piece (r : Retracts V e S ⊤) (t : Retracts W e' D ⊤)
    (h : ∀ x, p (e x) = e' (p x)) {f : S →ₗ[K] D}
    (he : ∀ x : S, (f x).val = p x.val) (ho : Function.Surjective p) :
    Function.Surjective f := by
  intro y
  obtain ⟨x,hx⟩ := ho y.val
  refine ⟨⟨e x,r.mem x trivial⟩,Subtype.ext ?_⟩
  rw [he]
  exact (h x).trans ((congrArg e' hx).trans (t.fixes _ y.property))

variable [CharP K 2] [Algebra.FiniteType K A]
    {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : L.AlgebraAction B} {Y : L.AlgebraAction C} {g : B →ₐ[K] C}
    {P : Submodule K B} {Q : Submodule K C} {a : B →ₗ[K] B} {b : C →ₗ[K] C}

theorem compatible (red : L.Reductive)
    (H : RationalRestriction d (L.separating_of_smooth red.smooth) X Y g)
    (J : d.GoodFiltration Y) (r : Retracts X.rep a P ⊤) (t : Retracts Y.rep b Q ⊤)
    [Module.Finite K P] [Module.Finite K Q] (h : ∀ x, g (a x) = b (g x))
    {f : P →ₗ[K] Q} (he : ∀ x : P, (f x).val = g x.val) :
    FiniteRestriction d (L.separating_of_smooth red.smooth) X.rep Y.rep f := by
  obtain ⟨I,_,_⟩ := H.source
  obtain ⟨I',_,_,_⟩ := H.kernel
  have hs := r.finite_series red (algebra_sub I).some
  have ht := t.finite_series red (algebra_sub J).some
  have hk : Module.Finite K (P ⊓ LinearMap.ker g.toLinearMap : Submodule K B) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left)
      (Submodule.inclusion_injective _)
  have r' := retracts_kernel (p := g.toLinearMap) (e' := b) r h
  exact exact_of_series red hs ht (r'.finite_series red I') H.equivariant he
    (onto_piece (p := g.toLinearMap) r t h he H.onto)


end
end PhaseTwo.ABDegree
