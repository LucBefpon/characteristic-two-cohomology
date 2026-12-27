import PhaseTwo.DerivedCoverDiagonal

/-!
# A finite family of conjugate functions is constant
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

variable {X Y : Type} [Group X] {f : X → Y}

theorem NoFiniteImage.orbit (hn : NoFiniteImage X) (hf : (Set.range f).Finite)
    (hm : ∀ a b, f a = f b → ∀ x, f (a*x) = f (b*x)) (x : X) : f x = f 1 := by
  let T := Set.range f
  let := hf.to_subtype
  let q (x : X) : T := ⟨f x,x,rfl⟩
  choose r hr using fun t : T => t.property
  let act (a : X) (u : T) : T := q (r u*a)
  have he (a b : X) : act a (q b) = q (b*a) := Subtype.ext (hm _ _ (hr (q b)) a)
  have hq : Function.Surjective q := fun t => ⟨r t,Subtype.ext (hr t)⟩
  have ha (a b : X) (u : T) : act a (act b u) = act (b*a) u := by
    obtain ⟨u,rfl⟩ := hq u
    rw [he b u,he a (u*b),he (b*a) u,mul_assoc]
  have hu (u : T) : act 1 u = u := by
    obtain ⟨u,rfl⟩ := hq u
    rw [he,mul_one]
  let φ : X →* Equiv.Perm T :=
    { toFun := fun a => ⟨act a⁻¹,act a,fun u => by rw [ha,inv_mul_cancel,hu],
        fun u => by rw [ha,mul_inv_cancel,hu]⟩
      map_one' := Equiv.ext fun u => (congrArg (fun a => act a u) inv_one).trans (hu u)
      map_mul' := fun a b => Equiv.ext fun u =>
        (congrArg (fun z => act z u) (mul_inv_rev a b)).trans (ha _ _ u).symm }
  have h : act (x⁻¹)⁻¹ (q 1) = q 1 :=
    congrArg (fun e : Equiv.Perm T => e (q 1)) (hn _ φ x⁻¹)
  rw [inv_inv,he,one_mul] at h
  exact congrArg Subtype.val h

end
end PhaseTwo.DerivedCover

