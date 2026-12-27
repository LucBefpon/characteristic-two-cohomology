import PhaseTwo.ManuscriptLateSpinClosure

/-! # Corollaries 12.4 and 12.5, vanishing of the quadratic defect in even dimension -/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool} {α β : F.P} {a b : Slot n} {i j : Fin n}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
open CharTwo.Symbol PhaseTwo.Span
namespace Vector
variable (M : Vector d n alt) {x y : G.lie}

theorem vector_translate (g : G.Point K) (a : Slot n) :
    M.w a + ∑ i, g.eval (M.w i) • M.V.mat a i = algebraMap K A (g.eval (M.w a)) +
      ∑ i, g.eval (M.V.mat a i) • (AffineGroup.conjugate g⁻¹).pull (M.w i) := by
  apply M.sep
  intro h
  have he : g*h = (g*h*g⁻¹)*g := by group
  have h' := congrArg (fun x : G.Point K => x.eval (M.w a)) he
  simp only [M.w_product g h,M.w_product (g*h*g⁻¹) g] at h'
  simp only [map_add,map_sum,map_smul,smul_eq_mul,AlgHom.commutes,
    Algebra.algebraMap_self_apply,localAd_pull]
  exact h'.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _))

theorem defect_column (he : alt = true) (g : G.Point K) (x : G.lie) (b : Slot n) :
    ∑ i, g.eval (M.w i) * M.P x i b = 0 := by
  have hv (y : G.lie) (a : Slot n) : y.val.lin (M.w a) = 0 := by
    have h := M.v_even he y (mate a)
    rwa [v,mate_mate,jetCovector_apply] at h
  have hc (a : Slot n) : x.val.lin ((AffineGroup.conjugate g⁻¹).pull (M.w a)) = 0 :=
    hv (localAd g x) a
  have h₀ (t : K) : x.val.lin (algebraMap K A t) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,((mem_lie _).mp x.property).one,smul_zero]
  have h := congrArg x.val.lin (M.vector_translate g (mate b))
  simp only [map_add,map_sum,map_smul,hv,hc,h₀,mul_zero,Finset.sum_const_zero,zero_add,
    smul_eq_mul] at h
  exact h

theorem w_zero (he : alt = true) (a : Slot n) : M.w a = 0 := by
  apply M.sep
  intro g
  obtain ⟨j,hj,_⟩ := outside M.c.size a.1 a.1
  let b := e j
  have hab : a.1 ≠ b.1 := hj
  obtain ⟨x,hx,hp⟩ := M.long_unit hab
  have h := M.defect_column he g x b
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),hp,mul_one] at h
  · exact h.trans (map_zero _).symm
  intro i _ hi
  apply mul_eq_zero_of_right
  by_contra hz
  rcases M.long_support hx hab hz with ⟨h,_⟩|⟨h,_⟩
  · exact hi h.symm
  exact hab (congrArg Prod.fst h)

end Vector
end
end PhaseTwo.ManuscriptLate.Orthogonal
