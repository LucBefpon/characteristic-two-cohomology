import CharTwo.VertexDualityTerms

/-!
# Division by a regular element on coinduced Hom

Annihilation by the old relations means factorization through their
quotient. Multiplication by the next element is injective there, so the
injective term extends the factored map along that multiplication.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}

theorem Kills.sub {x y : Hom K P T n} (hx : Kills q S x) (hy : Kills q S y) :
    Kills q S (x-y) := fun j hj => by rw [act_sub_right,hx j hj,hy j hj,sub_zero]

theorem Kills.acted {x : Hom K P T n} (hx : Kills q S x) (t : T) : Kills q S (act t x) := by
  intro j hj
  rw [act_mul,mul_comm,←act_mul,hx j hj,act_zero]

theorem Kills.diff {x : Hom K P T n} (hx : Kills q S x) :
    Kills q S (homD K P T n x) :=
  fun j hj => by rw [act_diff,hx j hj,map_zero]

theorem Kills.enlarge [DecidableEq ι] {x : Hom K P T n} (hx : Kills q S x)
    (he : act (q i) x = 0) : Kills q (insert i S) x := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | h
  · exact he
  exact hx _ h

theorem Kills.old [DecidableEq ι] {x : Hom K P T n} (hx : Kills q (insert i S) x) :
    Kills q S x := fun j hj => hx j (Finset.mem_insert_of_mem hj)

theorem Kills.new [DecidableEq ι] {x : Hom K P T n} (hx : Kills q (insert i S) x) :
    act (q i) x = 0 := hx i (Finset.mem_insert_self _ _)

theorem Regular.divide (hr : Regular q) (hi : i ∉ S)
    {x : Hom K P T (n+1)} (hx : Kills q S x) :
    ∃ y : Hom K P T (n+1), Kills q S y ∧ act (q i) y = x := by
  let ρ := Ideal.Quotient.mkₐ P (ideal q S)
  let d := mul P (ρ (q i))
  have hd : Function.Injective d := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mkₐ_surjective P (ideal q S) u
    change ρ (q i) * ρ t = 0 at hu
    rw [←map_mul] at hu
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hr S i hi t (Ideal.Quotient.eq_zero_iff_mem.mp hu))
  let f : (T ⧸ ideal q S) →ₗ[P] I K P (n+1) :=
    ((ideal q S).restrictScalars P).liftQ x (fun a ha => (kills_iff.mp hx) a ha)
  obtain ⟨g,hg⟩ := injective K P n d hd f
  refine ⟨g.comp ρ.toLinearMap,kills_iff.mpr (fun a ha => ?_),LinearMap.ext fun a => ?_⟩
  · change g (ρ a) = 0
    rw [show ρ a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  change g (ρ (q i*a)) = x a
  rw [map_mul]
  exact LinearMap.congr_fun hg (ρ a)

end
end CharTwo.Canonical.Ambient
