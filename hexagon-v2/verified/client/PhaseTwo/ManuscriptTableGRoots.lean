import PhaseTwo.ManuscriptTableGeneral
import CharTwo.ExampleG2SL4Lie

/-!
# The G₂ roots for the table following Corollary 9.3

Use the printed convention with the short simple root first. The
coordinates refer to the roots of the actual flag and group through
`HasType`. The six positive roots come from the checked G₂ table.
-/

noncomputable section
namespace PhaseTwo.ManuscriptTable.GTwo

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 50000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Span
open CharTwo.DegreeTable CharTwo.G2SL4
open _root_.PhaseTwo.ManuscriptOrbit

variable (ht : HasType d typeG2)

def rt (i j : ℤ) : F.P := i • ht.simple 0 + j • ht.simple 1

section Coordinates

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem rt_map (i j : ℤ) : rt ht i j = ht.rootMap ![i,j] := by
  simp only [rt,HasType.rootMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem rt_eq {i j k l : ℤ} : rt ht i j = rt ht k l ↔ i = k ∧ j = l := by
  rw [rt_map,rt_map,ht.rootMap_injective.eq_iff]
  exact ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,fun ⟨h,h'⟩ => by rw [h,h']⟩

theorem short : ht.simple 0 = rt ht 1 0 := by rw [rt,one_smul,zero_smul,add_zero]

theorem long : ht.simple 1 = rt ht 0 1 := by rw [rt,one_smul,zero_smul,zero_add]

theorem plus (i j k l : ℤ) : rt ht i j + rt ht k l = rt ht (i+k) (j+l) := by
  simp only [rt,add_smul]
  abel

theorem neg (i j : ℤ) : -rt ht i j = rt ht (-i) (-j) := by
  simp only [rt,neg_smul,neg_add]

theorem minus (i j k l : ℤ) : rt ht i j - rt ht k l = rt ht (i-k) (j-l) := by
  rw [sub_eq_add_neg,neg,plus,sub_eq_add_neg,sub_eq_add_neg]

theorem times (z i j : ℤ) : z • rt ht i j = rt ht (z*i) (z*j) := by
  simp only [rt,smul_add,mul_smul]

theorem pair₀ (i j : ℤ) :
    Lattice.pair (rt ht i j) (d.coroot (ht.simple 0)) = 2*i - 3*j := by
  rw [rt,add_pair,smul_pair,smul_pair,HasType.simple,HasType.simple,ht.cartan,
    ht.cartan,g2Cartan_eq,g2Cartan_eq]
  change i*2 + j*(-3) = _
  ring

theorem pair₁ (i j : ℤ) :
    Lattice.pair (rt ht i j) (d.coroot (ht.simple 1)) = 2*j - i := by
  rw [rt,add_pair,smul_pair,smul_pair,HasType.simple,HasType.simple,ht.cartan,
    ht.cartan,g2Cartan_eq,g2Cartan_eq]
  change i*(-1) + j*2 = _
  ring

theorem coordinates (sc : SimplyConnected ht) (x : F.P) : ∃ i j, x = rt ht i j := by
  let a := sc.weightEquiv x 0
  let b := sc.weightEquiv x 1
  refine ⟨2*a+3*b,a+2*b,sc.weightEquiv.injective ?_⟩
  funext i
  fin_cases i
  · change a = Lattice.pair _ (d.coroot (ht.simple 0))
    rw [pair₀]
    ring
  change b = Lattice.pair _ (d.coroot (ht.simple 1))
  rw [pair₁]
  ring

theorem refl₀ (i j : ℤ) :
    d.rootReflection (ht.simple 0) (rt ht i j) = rt ht (3*j-i) j := by
  rw [reflection_apply,pair₀,short,times,minus,rt_eq]
  omega

theorem refl₁ (i j : ℤ) :
    d.rootReflection (ht.simple 1) (rt ht i j) = rt ht i (i-j) := by
  rw [reflection_apply,pair₁,long,times,minus,rt_eq]
  omega

end Coordinates

def Positive (i j : ℤ) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
  (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2)

private theorem table (i j : ℤ) : ![i,j] ∈ typeG2.posRoots ↔ Positive i j := by
  rw [← g2PosRoot_surj,Finset.mem_image]
  constructor
  · rintro ⟨k,_,he⟩
    have h0 := (congrFun he 0).symm
    have h1 := (congrFun he 1).symm
    change i = g2PosRoot k 0 at h0
    change j = g2PosRoot k 1 at h1
    rw [h0,h1]
    fin_cases k <;> simp [g2PosRoot,Positive]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨0,Finset.mem_univ _,rfl⟩
  · exact ⟨1,Finset.mem_univ _,rfl⟩
  · exact ⟨2,Finset.mem_univ _,rfl⟩
  · exact ⟨3,Finset.mem_univ _,rfl⟩
  · exact ⟨4,Finset.mem_univ _,rfl⟩
  · exact ⟨5,Finset.mem_univ _,rfl⟩

theorem positive (red : G.Reductive) (i j : ℤ) :
    rt ht i j ∈ d.roots ↔ Positive i j := by
  rw [rt_map,ht.mem_roots_iff red,← table]
  exact ⟨fun ⟨_,h,e⟩ => ht.rootMap_injective e ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem signed (red : G.Reductive) (i j : ℤ) :
    rt ht i j ∈ d.signedRoots ↔ Positive i j ∨ Positive (-i) (-j) := by
  rw [mem_signedRoots,neg,positive ht red,positive ht red]

theorem negative (red : G.Reductive) (sc : SimplyConnected ht) (x : F.P) :
    d.w₀ x = -x := by
  obtain ⟨i,j,rfl⟩ := coordinates ht sc x
  rw [rt,map_add,map_smul,map_smul,ht.w₀_simple red,ht.w₀_simple red,typeG2_opp,
    typeG2_opp,smul_neg,smul_neg,neg_add]

end PhaseTwo.ManuscriptTable.GTwo
