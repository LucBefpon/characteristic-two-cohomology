import CharTwo.SymbolRankOneReflection

/-!
# Symmetry of the three parameter values in characteristic two

For a representative g = x y z, let u = z x be in the positive line.
The three parameter values are involutions, so g u g = u. The coroot
contracts u and is reversed by g. Opposite limits force u to be one.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a : F.P} {g u : G.Point K}

theorem Reflects.opposite (h : d.Reflects a g) (ha : a ∈ d.roots)
    (hu : F.Contracts (d.coroot a) u) (he : g*u*g = u) :
    F.HasLimit (-(d.coroot a)) u (g*g) := by
  intro b
  obtain ⟨p,hp,ep⟩ := hu.limit (G.biaction (g⁻¹,g) b)
  refine ⟨p,?_,fun z => ?_⟩
  · rw [hp,← G.regular_apply,G.biaction_regular,inv_inv,mul_one]
    rfl
  rw [ep,← G.regular_apply,G.biaction_regular,inv_inv]
  let t := F.T.τ (cocharacter (d.coroot a) z)
  have ht : F.T.τ (cocharacter (-d.coroot a) z) = t⁻¹ := by
    have he : cocharacter (-d.coroot a) z = (cocharacter (d.coroot a) z)⁻¹ :=
      funext fun _ => zpow_neg _ _
    rw [he,map_inv]
  have h₁ : t*g = g*t⁻¹ := h.flip ha z
  have h₂ : t⁻¹*g = g*t := by
    have hh := congrArg (fun x => t⁻¹*x*t) h₁
    exact (by simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hh.symm)
  have hh : g*(t*u*t⁻¹)*g = t⁻¹*u*t := by
    calc
      _ = (g*t)*u*(t⁻¹*g) := by simp only [mul_assoc]
      _ = (t⁻¹*g)*u*(g*t) := by rw [← h₂,h₂]
      _ = t⁻¹*(g*u*g)*t := by simp only [mul_assoc]
      _ = _ := by rw [he]
  rw [ht,inv_inv]
  exact congrArg (fun x : G.Point K => x.eval b) hh

theorem Reflects.trivial [Infinite K] (h : d.Reflects a g) (ha : a ∈ d.roots)
    (hu : F.Contracts (d.coroot a) u) (he : g*u*g = u) : u = 1 :=
  hu.limit.constant (h.opposite ha hu he)

private theorem cancel_three {H : Type} [Group H] {x y z : H} (hx : x*x = 1)
    (hy : y*y = 1) (hz : z*z = 1) (hc : x*z = z*x) :
    x*y*z*(z*x)*(x*y*z) = z*x := by
  have h (a : H) (ha : a*a = 1) (b : H) : a*(a*b) = b := by rw [← mul_assoc,ha,one_mul]
  simp only [mul_assoc,h z hz,h x hx,h y hy,hc]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem RootLines.symmetric (p : d.RootLines) (h : d.RootRank) (hr : d.NoDouble)
    (ha : a ∈ d.roots) :
    ∃ c b : K, d.Reflects a ((p.upper _ ha).u c * (p.lower _ ha).u b * (p.upper _ ha).u c) := by
  let P := p.upper _ ha
  let M := p.lower _ ha
  obtain ⟨c,b,e,hg⟩ := p.representative h hr ha
  have hu : F.Contracts (d.coroot a) (P.u e * P.u c) := by
    rw [← P.add]
    exact P.contracted _ (by rw [(d.reflection _ ha).1];decide) _
  have he := hg.trivial ha hu (cancel_three
    (by rw [← P.add,CharTwo.add_self_eq_zero,P.zero])
    (by rw [← M.add,CharTwo.add_self_eq_zero,M.zero])
    (by rw [← P.add,CharTwo.add_self_eq_zero,P.zero])
    (by rw [← P.add,add_comm,P.add]))
  have hh : P.u e = P.u c := (eq_inv_of_mul_eq_one_left he).trans (P.involution c)
  refine ⟨c,b,?_⟩
  change d.Reflects a (P.u c * M.u b * P.u e) at hg
  rwa [hh] at hg

end
end CharTwo.AffineGroup.Flag.Data
