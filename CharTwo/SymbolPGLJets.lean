import CharTwo.SymbolPGLReductive

/-!
# Linear coordinates and the tangent map of the central quotient

The three coordinates are the linear symbols of a², ab, ac. The first
survives on the quotient although its pullback has zero linear symbol.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup MvPolynomial
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] finite_type

abbrev Q := (group K).Q
abbrev J := (group K).linearJet
abbrev l := J K (aa K)
abbrev u := J K (ab K)
abbrev v := J K (ac K)

theorem eps_aa : (group K).ε (aa K) = 1 := by
  rw [aa,counit_q,show x K ia = SL2.a K from rfl,SL2.ε_a,one_mul]

theorem eps_ab : (group K).ε (ab K) = 0 := by
  rw [ab,counit_q,show x K ib = SL2.b K from rfl,
    ((S K).mem_m _).mp (SL2.b_mem K),mul_zero]

theorem eps_ac : (group K).ε (ac K) = 0 := by
  rw [ac,counit_q,show x K ic = SL2.c K from rfl,
    ((S K).mem_m _).mp (SL2.c_mem K),mul_zero]

theorem eps_b (j : I) : (group K).ε (q K ib j) = 0 := by
  rw [counit_q,show x K ib = SL2.b K from rfl,
    ((S K).mem_m _).mp (SL2.b_mem K),zero_mul]

theorem eps_c (j : I) : (group K).ε (q K ic j) = 0 := by
  rw [counit_q,show x K ic = SL2.c K from rfl,
    ((S K).mem_m _).mp (SL2.c_mem K),zero_mul]

theorem jet_q (i j : I) :
    J K (q K i j) = (group K).ε (q K ia i) • J K (q K ia j) +
      (group K).ε (q K ia j) • J K (q K ia i) - (group K).ε (q K i j) • l K := by
  have h := congrArg (J K) (exchange K ia ia i j)
  change J K (aa K * q K i j) = _ at h
  rw [J,linearJet_product,eps_aa,one_smul,linearJet_product] at h
  exact eq_sub_of_add_eq h

theorem jet_bb : J K (bb K) = 0 := by
  rw [bb,jet_q,eps_b]
  change (group K).ε (ab K) • _ + (group K).ε (ab K) • _ - (0 : K) • _ = _
  rw [eps_ab,zero_smul,zero_smul,add_zero,sub_zero]

theorem jet_bc : J K (bc K) = 0 := by
  rw [bc,jet_q,eps_b]
  change (group K).ε (ab K) • _ + (group K).ε (ac K) • _ - (0 : K) • _ = _
  rw [eps_ab,eps_ac,zero_smul,zero_smul,zero_smul,add_zero,sub_zero]

theorem jet_cc : J K (cc K) = 0 := by
  rw [cc,jet_q,eps_c]
  change (group K).ε (ac K) • _ + (group K).ε (ac K) • _ - (0 : K) • _ = _
  rw [eps_ac,zero_smul,zero_smul,add_zero,sub_zero]

theorem jet_ae : J K (ae K) = 0 := by
  have h := congrArg (J K) (det K)
  rw [map_sub,jet_bc,sub_zero] at h
  exact h.trans (group K).linearJet_one

theorem jet_induction {p : Q K → Prop}
    (hl : p (l K)) (hu : p (u K)) (hv : p (v K)) (hz : p 0)
    (add : ∀ a b, p a → p b → p (a+b))
    (sub : ∀ a b, p a → p b → p (a-b))
    (smul : ∀ (r : K) a, p a → p (r • a))
    (z : B K) : p (J K z) := by
  have hx (i : I) : p (J K (q K ia i)) := by
    obtain ⟨i,j⟩ := i
    fin_cases i <;> fin_cases j
    · exact hl
    · exact hu
    · exact hv
    · exact (jet_ae K).symm ▸ hz
  induction z using q_induction K with
  | gen i j =>
    rw [jet_q]
    exact sub _ _ (add _ _ (smul _ _ (hx _)) (smul _ _ (hx _))) (smul _ _ hl)
  | scalar r => rw [J,linearJet_scalar]; exact hz
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | mul a b ha hb =>
    rw [J,linearJet_product]
    exact add _ _ (smul _ _ hb) (smul _ _ ha)

theorem jet_ext {R : Type} [CommRing R] [Algebra K R] {f g : Q K →ₐ[K] R}
    (hl : f (l K) = g (l K)) (hu : f (u K) = g (u K)) (hv : f (v K) = g (v K)) :
    f = g := by
  apply (group K).vector_injective
  apply LinearMap.ext
  intro z
  exact jet_induction K (p := fun a => f a = g a) hl hu hv (by rw [map_zero,map_zero])
    (fun _ _ ha hb => by rw [map_add,map_add,ha,hb])
    (fun _ _ ha hb => by rw [map_sub,map_sub,ha,hb])
    (fun _ _ ha => by rw [map_smul,map_smul,ha]) z

theorem pull_l : (projection K).pullQ (l K) = 0 := by
  rw [l,J,Hom.pullQ_linearJet,projection_pull,aa,incl_q,linearJet_product,twice K]

theorem pull_u : (projection K).pullQ (u K) = SL2.u K := by
  rw [u,J,Hom.pullQ_linearJet,projection_pull,ab,incl_q,linearJet_product,
    show x K ia = SL2.a K from rfl,show x K ib = SL2.b K from rfl,SL2.ε_a,
    ((S K).mem_m _).mp (SL2.b_mem K),one_smul,zero_smul,add_zero]

theorem pull_v : (projection K).pullQ (v K) = SL2.v K := by
  rw [v,J,Hom.pullQ_linearJet,projection_pull,ac,incl_q,linearJet_product,
    show x K ia = SL2.a K from rfl,show x K ic = SL2.c K from rfl,SL2.ε_a,
    ((S K).mem_m _).mp (SL2.c_mem K),one_smul,zero_smul,add_zero]

end
end CharTwo.PGL2
