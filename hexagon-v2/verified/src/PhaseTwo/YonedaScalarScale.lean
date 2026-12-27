import PhaseTwo.YonedaScalarCoefficient

/-! # Scalar multiplication of comparison diagrams -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
set_option autoImplicit false
variable {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
  {ε : A →ₐ[K] K} {X Y : Obj A} {n p : ℕ} {u : ToI ε X} {v : ToI ε Y}

theorem row_scale {s : Short X Y} (r : s.Rep ε p u v) (c : K) :
    s.Rep ε p (c • u) (c • v) := by
  obtain ⟨f,hf,hi,hp⟩ := r
  refine ⟨c • f,fun m => ?_,fun x => congrArg (c • ·) (hi x),fun m => ?_⟩
  · exact (term ε p).smul_of_tower_mem c (hf m)
  · change δ ε (c • f m) = c • v (s.p m)
    rw [LinearMap.map_smul_of_tower,hp]

theorem sequence_scale {e : Seq X Y n} (r : e.Rep ε p u v) (c : K) :
    e.Rep ε p (c • u) (c • v) := by
  induction r with
  | one t => exact .one (row_scale t c)
  | cons t _ ih => exact .cons (row_scale t c) ih

omit [Module.Finite K A] in
theorem into_scale (z : Cycle ε) (c : K) :
    into ε (c • z) = c • into ε z :=
  map_smul (homEquiv ε) c z.val

end
end PhaseTwo.YonedaScalar
