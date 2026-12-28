module

public import GeoConnection

@[expose] public section

/-!
# Recovering the angular velocity from stretch and its divergence

The rational formula only uses the three by three field and its row
divergence. At a modeled point the normal direction contributes zero
to the invariants. The denominator is exactly the positive oriented
area of the two differentiated columns.
-/
noncomputable section
namespace Thomson.DyadicGeo

def spinDenom (M : Fin 3 × Fin 3 → ℝ) :=
  1 + (∑ i, M (i,i)) + ((∑ i, M (i,i))^2 -
    ∑ i, ∑ k, M (i,k) * M (k,i)) / 2

def recoverSpin (M : Fin 3 × Fin 3 → ℝ) (w : Fin 3 → ℝ) (i : Fin 3) :=
  (w i + ∑ k, M (i,k) * w k) / spinDenom M

theorem Axes.trace_sq (f : Axes) (a b c : ℝ) :
    (∑ i, ∑ k, f.eval a b c i k * f.eval a b c k i) = a^2 + 2*b^2 + c^2 := by
  have col (i k : Fin 3) :
      f.eval a b c k i = (a*f.x i+b*f.y i)*f.x k + (b*f.x i+c*f.y i)*f.y k := by
    rw [Axes.eval,Axes.form]
    ring
  have h (i : Fin 3) : (∑ k, f.eval a b c i k * f.eval a b c k i) =
      (a*f.x i+b*f.y i)^2 + (b*f.x i+c*f.y i)^2 := by
    conv_lhs => arg 2; ext k; rhs; rw [col]
    rw [f.mul_vec]
    ring
  simp_rw [h]
  refine (f.quadratic (a^2+b^2) (2*a*b+2*b*c) (b^2+c^2) 0 0 ?_).trans (by ring)
  intro i
  ring

namespace PolarJet
variable (j : PolarJet) (f : Axes)

theorem denominator :
    spinDenom (j.tensor f) = (1+j.s11)*(1+j.s22) - j.s12^2 := by
  simp only [spinDenom,tensor]
  rw [f.trace,f.trace_sq]
  ring

theorem denominator_positive : 0 < spinDenom (j.tensor f) := by
  have unit : j.U * star j.U = 1 := by
    rw [mul_comm,Complex.star_def,Complex.conj_mul',j.U_norm,Complex.ofReal_one,one_pow]
  have eq : star (star j.U*j.a) * (star j.U*j.b) = star j.a*j.b := by
    rw [star_mul,star_star,mul_assoc,← mul_assoc j.U,unit,one_mul]
  have h := j.pos
  rw [← eq,congrFun Complex.star_def (star j.U*j.a),Complex.mul_im,Complex.conj_re,
    Complex.conj_im,j.re_b] at h
  rw [j.denominator]
  unfold s11 s12 s22
  unfold s12 at h
  linarith only [h]

theorem recovery :
    recoverSpin (j.tensor f) (fun i => ∑ k, j.change f i k) = j.omega f := by
  let A := (1+j.s22)*j.xangle-j.s12*j.yangle
  let B := (1+j.s11)*j.yangle-j.s12*j.xangle
  have row (i : Fin 3) : (∑ k, j.change f i k) = A*f.x i + B*f.y i := by
    simp only [change]
    rw [f.divergence,j.curl_re,j.curl_im]
  funext i
  dsimp only [recoverSpin]
  rw [div_eq_iff (j.denominator_positive f).ne',j.denominator]
  simp only [row,tensor]
  rw [f.mul_vec]
  unfold A B omega
  ring

end PolarJet

end Thomson.DyadicGeo
