import CharTwo.VertexStageLimit

/-!
# Universal property of the inverse limit in rational representations

Compatibility is against the duals of the quotient pullbacks. Every
compatible family of rational linear maps factors through the limit
by a unique rational linear map.
-/
namespace CharTwo.Canonical.Stage.Tower
noncomputable section
open Direct AffineGroup
set_option autoImplicit false
variable {K R A W : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R} {h : Graded U X}
    [AddCommGroup W] [Module K W] {n : ℕ} {p : ℤ}

def assemble (f : ∀ m, W →ₗ[K] Module.Dual K (Piece U m n (-p)))
    (he : ∀ {m k} (e : m ≤ k) w, (transition U e n (-p)).dualMap (f k w) = f m w) :
    W →ₗ[K] LimitDual U n p where
  toFun w := ⟨fun m => f m w,fun {_ _} e x => LinearMap.congr_fun (he e w) x⟩
  map_add' x y := Subtype.ext (funext fun m => map_add (f m) x y)
  map_smul' c x := Subtype.ext (funext fun m => map_smul (f m) c x)

variable [CharP K 2] [IsNoetherianRing R] [Module.Finite K (U.space 0)]
    [Module.Finite K (LocalCohomology U n (-p))]
    (Y : Tower h) (L : Internal U) (hd : G.separating) (V : G.Representation W)

theorem limit_universal (f : ∀ m, W →ₗ[K] Module.Dual K (Piece U m n (-p)))
    (hf : ∀ m, V.TestMap (Y.pieceDual L hd m n (-p)) (f m))
    (he : ∀ {m k} (e : m ≤ k) w, (transition U e n (-p)).dualMap (f k w) = f m w) :
    ∃! a : W →ₗ[K] LimitDual U n p, V.TestMap (Y.limit L hd n p) a ∧
      ∀ m, (coordinate U m n p).comp a = f m := by
  refine ⟨assemble f he,⟨test hd _ _ _ ?_,fun _ => rfl⟩,fun t ht => ?_⟩
  · intro g w
    apply Subtype.ext
    funext m
    change coordinate U m n p ((Y.limit L hd n p).onPoints g (assemble f he w)) = _
    rw [Y.limit_point,←Y.coordinate_point L hd]
    exact (Representation.intertwines_points hd _ _ _).mp
      ((Representation.intertwines_test _ _ _).mpr (hf m)) g w
  apply LinearMap.ext
  intro w
  exact Subtype.ext (funext fun m => LinearMap.congr_fun (ht.2 m) w)

end
end CharTwo.Canonical.Stage.Tower
