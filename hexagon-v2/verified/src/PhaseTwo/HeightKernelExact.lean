import PhaseTwo.HeightKernelPair

/-! # Rational exactness of the level and layer sequences on all test algebras -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
variable {K M N D : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup D] [Module K D]
    {P Q : Submodule K M} {P' Q' : Submodule K N}
variable {A : Type} [CommRing A] [Algebra K A] {L : AffineGroup K A}
    {V : L.Representation M} {W : L.Representation N}


/-- A short exact sequence of rational representations, with exactness
and functoriality after extension to every commutative test algebra. -/
structure UniversalExact (X : L.Representation M) (Y : L.Representation N)
    (Z : L.Representation D) (i : M →ₗ[K] N) (p : N →ₗ[K] D) : Prop where
  inclusion : X.TestMap Y i
  projection : Y.TestMap Z p
  injective : Function.Injective i
  exact : Function.Exact i p
  surjective : Function.Surjective p
  test : ∀ (R : Type) [CommRing R] [Algebra K R],
    Function.Injective (i.baseChange R) ∧ Function.Exact (i.baseChange R) (p.baseChange R) ∧
    Function.Surjective (p.baseChange R)

theorem universal_exact {X : L.Representation M} {Y : L.Representation N} {Z : L.Representation D}
    {i : M →ₗ[K] N} {p : N →ₗ[K] D}
    (hi : X.TestMap Y i) (hp : Y.TestMap Z p) (hin : Function.Injective i)
    (he : Function.Exact i p) (ho : Function.Surjective p) : UniversalExact X Y Z i p :=
  ⟨hi,hp,hin,he,ho,fun R _ _ => ⟨Representation.injective_test R hin,
    Representation.exact_test R he ho,LinearMap.baseChange_surjective R ho⟩⟩

variable {f : M →ₗ[K] N} (hp : P.map f = P') (hq : Q.map f = Q')

def levelOut : Q →ₗ[K] Q' :=
  (f.comp Q.subtype).codRestrict Q' fun x => hq.le ⟨x.val,x.property,rfl⟩

def levelIn (Q S : Submodule K M) : ↥(S ⊓ Q) →ₗ[K] Q := Submodule.inclusion inf_le_right

theorem levelOut_onto : Function.Surjective (levelOut hq) := by
  intro y
  obtain ⟨x,hx,e⟩ := hq.ge y.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem level_exact :
    Function.Exact (levelIn Q (LinearMap.ker f)) (levelOut hq) := by
  intro x
  constructor
  · intro hx
    have he : f x.val = 0 := congrArg Subtype.val hx
    exact ⟨⟨x.val,LinearMap.mem_ker.mpr he,x.property⟩,rfl⟩
  rintro ⟨y,rfl⟩
  exact Subtype.ext (LinearMap.mem_ker.mp y.property.1)

/-- The actual kernel, filtered source and target are represented as
pairs. Both horizontal sequences are rational short exact sequences. -/
structure ExactLayers (V : L.Representation M) (W : L.Representation N)
    (hp : P.map f = P') (hq : Q.map f = Q') where
  kernel : Pair V (LinearMap.ker f ⊓ P) (LinearMap.ker f ⊓ Q)
  source : Pair V P Q
  target : Pair W P' Q'
  stages : UniversalExact kernel.level source.level target.level
    (levelIn Q (LinearMap.ker f)) (levelOut hq)
  quotients : UniversalExact kernel.layer source.layer target.layer
    (pieceIn P Q (LinearMap.ker f)) (pieceOut hp hq)

theorem exact_layers (h : P ≤ Q) (hf : V.Intertwines W f)
    (hP : V.CoeffStable P) (hQ : V.CoeffStable Q) :
    Nonempty (ExactLayers V W hp hq) := by
  have ha := (Bar.FiniteGroup.intertwines_all _ _ _).mp hf
  have ki {T : Submodule K M} (ht : V.CoeffStable T) :
      V.CoeffStable (LinearMap.ker f ⊓ T) := by
    intro u x hx
    refine ⟨LinearMap.mem_ker.mpr ?_,ht u x hx.2⟩
    rw [← ha,LinearMap.mem_ker.mp hx.1,map_zero]
  have im {T : Submodule K M} (ht : V.CoeffStable T) : W.CoeffStable (T.map f) := by
    rintro u _ ⟨x,hx,rfl⟩
    exact ⟨_,ht u x hx,(ha u x).symm⟩
  obtain ⟨k⟩ := pair_exists (ki hP) (ki hQ)
  obtain ⟨s⟩ := pair_exists hP hQ
  obtain ⟨t⟩ := pair_exists (show W.CoeffStable P' by rw [← hp]; exact im hP)
    (show W.CoeffStable Q' by rw [← hq]; exact im hQ)
  have hid : V.Intertwines V LinearMap.id :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr fun _ _ => rfl
  exact ⟨⟨k,s,t,
    universal_exact (k.natural_level s hid fun _ hx => hx.2)
      (s.natural_level t hf fun x hx => hq.le ⟨x,hx,rfl⟩)
      (Submodule.inclusion_injective _) (level_exact hq) (levelOut_onto hq),
    universal_exact (k.natural s hid (fun _ hx => hx.2) (fun _ hx => hx.2))
      (s.natural t hf (fun x hx => hp.le ⟨x,hx,rfl⟩) (fun x hx => hq.le ⟨x,hx,rfl⟩))
      (pieceIn_injective _ _ _) (piece_exact hp hq h) (pieceOut_onto hp hq)⟩⟩


end
end PhaseTwo.HeightKernel
