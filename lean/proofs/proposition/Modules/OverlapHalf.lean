import CounterMatrices

open Matrix Filter
open scoped BigOperators MatrixOrder ComplexOrder Topology

namespace Overlap

noncomputable def symMean (n : ℕ) : Matrix (Words 2 n) (Words 2 n) ℂ :=
  (1/2:ℂ) • (tensor A n+tensor B n)

noncomputable def halfOverlap {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) : ℝ := (trace (CFC.sqrt A*CFC.sqrt B)).re

theorem mean_ge (n : ℕ) : tensor (D*D) n ≤ symMean n := by
  unfold symMean
  rw [A_fact,B_fact]
  exact tensor_mean_ge D X Y D_psd.isHermitian X_hermitian Y_psd inverses.1 inverses.2 n

theorem symMean_psd (n : ℕ) : (symMean n).PosSemidef :=
  mean_psd A B A_psd B_psd n

def zeroWord (n : ℕ) : Words 2 n := fun _ => 0

theorem tensor_proj (n : ℕ) : tensor P n = Matrix.diagonal
    (fun x => if x=zeroWord n then (1:ℂ) else 0) := by
  classical
  ext x y
  by_cases hxy : x=y
  · subst y
    by_cases hx : x=zeroWord n
    · subst x
      simp [tensor,P,zeroWord]
    · have he : ∃ i, x i≠0 := by
        by_contra! h
        exact hx (funext h)
      obtain ⟨i,hi⟩ := he
      rw [Matrix.diagonal_apply_eq,ite_eq_right hx]
      unfold tensor
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have hh : x i=1 := by omega
      simp [P,hh]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    have he : ∃ i, x i≠y i := by
      by_contra! h
      exact hxy (funext h)
    obtain ⟨i,hi⟩ := he
    unfold tensor
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    obtain hxi | hxi : x i=0 ∨ x i=1 := by omega
    · have hyi : y i=1 := by omega
      simp [P,hxi,hyi]
    · have hyi : y i=0 := by omega
      simp [P,hxi,hyi]

theorem trace_tensor_proj (n : ℕ) (M : Matrix (Words 2 n) (Words 2 n) ℂ) :
    trace (M*tensor P n) = M (zeroWord n) (zeroWord n) := by
  classical
  rw [tensor_proj,Matrix.trace]
  simp [Matrix.mul_diagonal, mul_ite]

theorem halfOverlap_eq_diag (n : ℕ) (M : Matrix (Words 2 n) (Words 2 n) ℂ) :
    halfOverlap M (tensor P n)=(CFC.sqrt M (zeroWord n) (zeroWord n)).re := by
  rw [halfOverlap,tensor_sqrt P P_psd,sqrtP_eq,trace_tensor_proj]

theorem halfOverlap_bound (n : ℕ) :
    (Real.sqrt (3/130))^n ≤ halfOverlap (symMean n) (tensor P n) := by
  rw [halfOverlap_eq_diag]
  have h := sqrt_diag_le (symMean n) (tensor (D*D) n) (mean_ge n) (zeroWord n)
  have hD : CFC.sqrt (D*D)=D := CFC.sqrt_mul_self D D_psd.nonneg
  have hD2 : (D*D).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose D
    rwa [D_psd.isHermitian.eq] at h
  rw [tensor_sqrt _ hD2 n,hD] at h
  have hd : tensor D n (zeroWord n) (zeroWord n)=(↑(Real.sqrt (3/130)):ℂ)^n := by
    simp [tensor,zeroWord,D,Matrix.smul_apply,smul_eq_mul,div_pow]
  rw [hd,← Complex.ofReal_pow,Complex.ofReal_re] at h
  exact h

theorem half_unrestricted : halfOverlap A P = Real.sqrt (1/52) := by
  rw [halfOverlap,sqrtA_eq,sqrtP_eq]
  have hp : P=Matrix.diagonal ![(1:ℂ),0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hp,Matrix.trace]
  simp [Matrix.mul_diagonal,Fin.sum_univ_two,R00]


end Overlap
