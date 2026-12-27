import PhaseTwo.ResidualRootSplit

/-!
# Embedding the residual fixed group

The geometric image consists exactly of the points centralizing the
inverted torus and fixed by the chosen lift.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 420000

variable {K A : Type} [Field K] 
    [CommRing A] [Algebra K A] 
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}

variable {B : Type} [CommRing B] [Algebra K B] {M : AffineGroup K B} {ι : M.Hom G}
    {hs : Function.Surjective π} {hρ : Function.Surjective ρ}

structure FixedEmbedding (F : G.Flag) (n : G.Point K)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    (ι : M.Hom G) : Prop where
  closed : ι.ClosedImmersion
  image : ∀ x : G.Point K, x ∈ ι.point.range ↔
    x ∈ transverse (subtorus F.T hs) ∧ n⁻¹*x*n = x

theorem fixed_closed (θ : G.Hom G) : G.Closed (fixed θ : Set (G.Point K)) := by
  apply closed_of_test
  intro x hx
  change θ.point x = x
  apply Point.ext
  apply AlgHom.ext
  intro a
  have hz := hx (θ.pull a - a) fun y hy => by
    rw [map_sub,← Hom.point_eval,show θ.point y = y from hy,sub_self]
  rwa [map_sub,← Hom.point_eval,sub_eq_zero] at hz

theorem fixed_embedding_of {C : Type} [CommRing C] [Algebra K C]
    {N : AffineGroup K C} {θ : N.Hom N} (j : N.Hom G) (k : M.Hom N)
    (hj : j.ClosedImmersion) (hk : k.ClosedImmersion)
    (hJ : (j.point (R := K)).range = transverse (subtorus F.T hs))
    (hH : (k.point (R := K)).range = fixed θ)
    (hθ : j.comp θ = (conjugate n).comp j) : FixedEmbedding F n hs (j.comp k) := by
  have ht (x : N.Point K) : j.point (θ.point x) = n⁻¹ * j.point x * n := by
    change (j.comp θ).point x = _
    rw [hθ]
    exact conjugate_at n (j.point x)
  refine ⟨?_,fun x => ?_⟩
  · intro b
    obtain ⟨c,rfl⟩ := hk b
    obtain ⟨a,rfl⟩ := hj c
    exact ⟨a,rfl⟩
  rw [← hJ]
  constructor
  · rintro ⟨m,rfl⟩
    have hm : θ.point (k.point m) = k.point m := hH.le ⟨m,rfl⟩
    exact ⟨⟨k.point m,rfl⟩,(ht (k.point m)).symm.trans (congrArg j.point hm)⟩
  rintro ⟨⟨z,rfl⟩,hx'⟩
  have hz : z ∈ fixed θ := hj.injective ((ht z).trans hx')
  obtain ⟨m,hm⟩ := hH.ge hz
  exact ⟨m,congrArg j.point hm⟩

theorem fixed_embedding {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
    (Hull.scheme (transverse (subtorus F.T hs)))}
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs)))) :
    FixedEmbedding F n hs
      ((Hull.incl (transverse (subtorus F.T hs))).comp (Hull.incl (fixed θ))) := by
  let J := transverse (subtorus F.T hs)
  exact fixed_embedding_of (Hull.incl J) (Hull.incl (fixed θ)) (Hull.onto J)
    (Hull.onto (fixed θ)) (Hull.rational J (central_closed _))
    (Hull.rational (fixed θ) (fixed_closed θ)) hθ

theorem lift_torus {T : G.Torus r} (hc : ι.ClosedImmersion) (ht : T.τ.range ≤ ι.point.range) :
    ∃ V : M.Torus r, ∀ t, ι.point (V.τ t) = T.τ t := by
  choose j hj using fun t => (show ∃ y, ι.point y = T.τ t from ht ⟨t,rfl⟩)
  let q : TorusPoints K r →* M.Point K :=
    { toFun := j
      map_one' := hc.injective (by rw [hj,map_one,map_one])
      map_mul' := fun a b => hc.injective (by rw [hj,map_mul,map_mul,hj,hj]) }
  have he (t) : ι.point (q t) = T.τ t := hj t
  refine ⟨⟨q,?_,?_,?_⟩,he⟩
  · have eq : (q.range : Set (M.Point K)) = ι.point ⁻¹' (T.τ.range : Set (G.Point K)) := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨t,(he t).symm⟩
      rintro ⟨t,ht⟩
      exact ⟨t,hc.injective ((he t).trans ht)⟩
    rw [eq]
    exact ι.preimage_closed T.closed
  · intro b
    obtain ⟨a,rfl⟩ := hc b
    obtain ⟨S,c,h⟩ := T.regular a
    exact ⟨S,c,fun t => by rw [← Hom.point_eval,he,h]⟩
  · intro i
    obtain ⟨a,h⟩ := T.coordinates i
    exact ⟨ι.pull a,fun t => by rw [← Hom.point_eval,he,h]⟩

end
end PhaseTwo.Residual

