import PhaseTwo.RepDFlag

/-!
# The literal integral closure and its rational good filtrations
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem good_pull {e : B ≃ₐ[K] C} (he : RationalIso X Y e) (J : d.GoodFiltration Y) :
    Nonempty (d.GoodFiltration X) := by
  let S := fun n => (J.stage n).comap e.toLinearMap
  have hS : ∀ n (g : G.Point K), ∀ x ∈ S n, X.act g x ∈ S n := by
    intro n g x hx
    change e (X.act g x) ∈ J.stage n
    rw [← he.act]
    exact J.stable n g _ hx
  refine ⟨⟨S,?_,?_,?_,hS,?_⟩⟩
  · apply bot_unique
    intro x hx
    change e x ∈ J.stage 0 at hx
    rw [J.zero,Submodule.mem_bot] at hx
    exact e.injective (hx.trans (map_zero e).symm)
  · exact fun m n h _ hx => J.mono h hx
  · exact fun x => J.exhaustive (e x)
  intro n
  rcases J.factor n with h | ⟨a,ha,p,hp,hk,heq⟩
  · left
    exact congrArg (fun T : Submodule K C => T.comap e.toLinearMap) h
  right
  let l : S (n+1) →ₗ[K] J.stage (n+1) :=
    { toFun x := ⟨e x.val,x.property⟩
      map_add' x y := Subtype.ext (map_add e x.val y.val)
      map_smul' t x := Subtype.ext (map_smul e t x.val) }
  refine ⟨a,ha,p.comp l,?_,fun x => hk (l x),?_⟩
  · intro z
    obtain ⟨y,rfl⟩ := hp z
    obtain ⟨x,hx⟩ := e.surjective y.val
    let x' : S (n+1) := ⟨x,show e x ∈ J.stage (n+1) from hx.symm ▸ y.property⟩
    exact ⟨x',congrArg p (show l x' = y from Subtype.ext hx)⟩
  intro g x
  exact (congrArg p (Subtype.ext (he.act g x.val).symm)).trans (heq g (l x))


variable [IsDomain B] {i : B →ₐ[K] C}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem normalizing_action (h : Normalizes X Y i) :
    ∃ Z : G.AlgebraAction (integralClosure B (FractionRing B)),
      Normalizes X Z (IsScalarTower.toAlgHom K B _) := by
  obtain ⟨e,he⟩ := normalization_equiv h
  obtain ⟨Z,hZ⟩ := Y.exists_of_surjective e.symm.toAlgHom e.symm.surjective (by
    intro v c hc
    have hz := e.symm.injective (hc.trans (map_zero _).symm)
    rw [hz,map_zero,map_zero])
  have hn := normalizes_post h (rationalIso_of_equivariant (e := e.symm) hZ)
  have h₀ : e.symm.toAlgHom.comp i = IsScalarTower.toAlgHom K B _ := by
    apply AlgHom.ext
    intro b
    change e.symm (i b) = algebraMap B _ b
    rw [← he,e.symm_apply_apply]
  exact ⟨Z,h₀ ▸ hn⟩

theorem literal_good (red : G.Reductive)
    {Z : G.AlgebraAction (integralClosure B (FractionRing B))}
    (hZ : X.Equivariant Z (IsScalarTower.toAlgHom K B _))
    (h : GoodNormalization d X) : Nonempty (d.GoodFiltration Z) := by
  obtain ⟨D,_,_,Y,j,hj,⟨J⟩⟩ := h
  obtain ⟨e,he⟩ := normalization_equiv hj
  let := hj.target
  let : CharP D 2 := charP_of_injective_ringHom (algebraMap K D).injective _
  apply good_pull (e := e) _ J
  apply rationalIso_of_points (G.separating_of_smooth red.smooth)
  intro g z
  obtain ⟨b,hb⟩ := normalization_squares hj z
  apply frobenius_inj D 2
  change (Y.act g (e z)) ^ 2 = (e (Z.act g z)) ^ 2
  rw [← map_pow,← map_pow,← map_pow,← map_pow,← hb,he,Equivariant.on_act hj.equivariant]
  have h' : Z.act g (algebraMap B _ b) = algebraMap B _ (X.act g b) := Equivariant.on_act hZ g b
  rw [h',he]

theorem literal_good_iff (red : G.Reductive) (d : F.Data)
    {Z : G.AlgebraAction (integralClosure B (FractionRing B))}
    (hZ : Normalizes X Z (IsScalarTower.toAlgHom K B _)) :
    GoodNormalization d X ↔ Nonempty (d.GoodFiltration Z) :=
  ⟨literal_good red hZ.equivariant,
   fun hg => ⟨_,inferInstance,inferInstance,Z,_,hZ,hg⟩⟩

end PhaseTwo.Rep
