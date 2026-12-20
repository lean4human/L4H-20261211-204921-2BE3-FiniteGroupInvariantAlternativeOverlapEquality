import MeanBound

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace Overlap

noncomputable def A : M 2 := !![(1:ℂ)/26,4/26;4/26,25/26]
noncomputable def B : M 2 := !![(1:ℂ)/26,-4/26;-4/26,25/26]
noncomputable def X : M 2 := !![(5:ℂ)/3,4/3;4/3,5/3]
noncomputable def Y : M 2 := !![(5:ℂ)/3,-4/3;-4/3,5/3]
def P : M 2 := !![1,0;0,0]
def Z : M 2 := !![1,0;0,-1]
noncomputable def D : M 2 := (Real.sqrt (3/130):ℂ) • !![1,0;0,5]
noncomputable def R : M 2 := (Real.sqrt (1/52):ℂ) • !![1,1;1,7]

theorem X_hermitian : X.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [X,Matrix.conjTranspose_apply]

theorem Y_psd : Y.PosSemidef := by
  let Q : M 2 := !![2,-1;-1,2]
  have h : Y = ((1/3:ℝ):ℂ) • (Q*Qᴴ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Y,Q,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.vecHead,Matrix.vecTail,map_ofNat,smul_eq_mul]
  rw [h]
  exact (Matrix.posSemidef_self_mul_conjTranspose Q).smul (by exact_mod_cast (by norm_num : (0:ℝ)≤1/3))

theorem X_psd : X.PosSemidef := by
  let Q : M 2 := !![2,1;1,2]
  have h : X = ((1/3:ℝ):ℂ) • (Q*Qᴴ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X,Q,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.vecHead,Matrix.vecTail,map_ofNat,smul_eq_mul]
  rw [h]
  exact (Matrix.posSemidef_self_mul_conjTranspose Q).smul (by exact_mod_cast (by norm_num : (0:ℝ)≤1/3))

theorem inverses : X*Y=1 ∧ Y*X=1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Y,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.one_apply])

theorem D_psd : D.PosSemidef := by
  have h : (!![1,0;0,5] : M 2).PosSemidef := by
    have h' : (!![1,0;0,5] : M 2)=Matrix.diagonal ![1,5] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h']
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  exact h.smul (by exact_mod_cast Real.sqrt_nonneg (3/130:ℝ))

theorem R_psd : R.PosSemidef := by
  have hp : (!![1,1;1,7] : M 2).PosSemidef := by
    have he : (!![1,1;1,7] : M 2) = Matrix.vecMulVec (![1,1] : Fin 2→ℂ) (star ![1,1]) +
        Matrix.diagonal ![0,6] := by
      ext i j
      fin_cases i <;> fin_cases j <;> (change _ = (_ * star (1:ℂ)) + _; norm_num [Matrix.diagonal_apply])
    rw [he]
    refine (Matrix.posSemidef_vecMulVec_self_star _).add (Matrix.PosSemidef.diagonal ?_)
    intro i
    fin_cases i <;> norm_num
  exact hp.smul (by exact_mod_cast Real.sqrt_nonneg (1/52:ℝ))

private theorem sqrtD_sq : ((Real.sqrt (3/130):ℝ):ℂ)^2 = 3/130 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrtR_sq : ((Real.sqrt (1/52):ℝ):ℂ)^2=1/52 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem A_fact : A=D*X*D := by
  unfold D
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,← pow_two,sqrtD_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,X,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]

theorem B_fact : B=D*Y*D := by
  unfold D
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,← pow_two,sqrtD_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B,Y,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]

theorem R_square : R*R=A := by
  unfold R
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,←pow_two,sqrtR_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]

theorem A_psd : A.PosSemidef := by
  rw [A_fact]; have h := X_psd.mul_mul_conjTranspose_same D; rwa [D_psd.isHermitian.eq] at h

theorem B_psd : B.PosSemidef := by
  rw [B_fact]; have h := Y_psd.mul_mul_conjTranspose_same D; rwa [D_psd.isHermitian.eq] at h

theorem A_trace : A.trace=1 := by norm_num [A,Matrix.trace,Fin.sum_univ_two]

theorem P_psd : P.PosSemidef := by
  have he : P=Matrix.vecMulVec (![1,0] : Fin 2→ℂ) (star ![1,0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.vecMulVec_apply]
  rw [he]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem P_trace : P.trace=1 := by norm_num [P,Matrix.trace,Fin.sum_univ_two]

theorem P_square : P*P=P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two]

theorem sqrtA_eq : CFC.sqrt A=R :=
  (CFC.sqrt_eq_iff _ _ A_psd.nonneg R_psd.nonneg).2 R_square

theorem sqrtP_eq : CFC.sqrt P=P :=
  (CFC.sqrt_eq_iff _ _ P_psd.nonneg P_psd.nonneg).2 P_square

theorem R00 : (R 0 0).re=Real.sqrt (1/52) := by
  change (↑(Real.sqrt (1/52)) * 1 : ℂ).re = _
  rw [mul_one,Complex.ofReal_re]
theorem D00 : (D 0 0).re=Real.sqrt (3/130) := by simp [D,Matrix.smul_apply]

theorem Z_conjA : Z*A*Zᴴ=B := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,B,Z,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.conjTranspose_apply]

theorem Z_conjP : Z*P*Zᴴ=P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,Z,Matrix.mul_apply,dotProduct,Matrix.vecMul,Fin.sum_univ_two,Matrix.conjTranspose_apply]


end Overlap
