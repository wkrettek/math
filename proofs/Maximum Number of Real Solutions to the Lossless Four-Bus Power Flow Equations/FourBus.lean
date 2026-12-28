import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximum number of real solutions to the lossless four-bus power flow equations

`exactlyTwenty` lists all real states of the positive integer example, with
a nonzero angular Jacobian determinant at each one. `noTwentyOne`
excludes a further state in any network with twenty distinct regular states.
The finite integer checks use kernel reduction.
-/

noncomputable section
namespace FourBus
open scoped Matrix

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- The symmetric 3 × 3 determinant with off-diagonal entries −d, −e, −f. -/
def symDet {R : Type} [Add R] [Sub R] [Mul R] (a b c d e f : R) :=
  a * (b*c - f*f) - d * (d*c + e*f) - e * (e*b + d*f)

/-- Determinant of the reduced Laplacian in line order 12, 13, 14, 23, 24, 34. -/
def lap {R : Type} [Add R] [Sub R] [Mul R] (a b c d e f : R) :=
  symDet (a+(d+e)) (b+(d+f)) (c+(e+f)) d e f

/-! ## The model

Bus 1 is (1, 0). The remaining unit vectors encode angles modulo 2π.
The oriented products below give sin(θᵢ − θⱼ) and cos(θᵢ − θⱼ).
-/

structure Phase where
  c : ℝ
  s : ℝ

structure State where
  p : Phase  -- bus 2
  q : Phase  -- bus 3
  r : Phase  -- bus 4

def Phase.unit (x : Phase) : Prop := x.c * x.c + x.s * x.s = 1
def sineDiff (x y : Phase) := x.s * y.c - x.c * y.s
def cosineDiff (x y : Phase) := x.c * y.c + x.s * y.s

/-- A four-bus network. The six real line weights may have either sign or be
    zero. The reference bus absorbs the negative sum of the three injections. -/
structure Grid where
  a : ℝ  -- 12
  b : ℝ  -- 13
  c : ℝ  -- 14
  d : ℝ  -- 23
  e : ℝ  -- 24
  f : ℝ  -- 34
  p₂ : ℝ
  p₃ : ℝ
  p₄ : ℝ

def netPower (x y z : Phase) (w u v : ℝ) :=
  w * x.s + (u * sineDiff x y + v * sineDiff x z)

def Solves (g : Grid) (x : State) : Prop :=
  x.p.unit ∧ x.q.unit ∧ x.r.unit ∧
  netPower x.p x.q x.r g.a g.d g.e = g.p₂ ∧
  netPower x.q x.p x.r g.b g.d g.f = g.p₃ ∧
  netPower x.r x.p x.q g.c g.e g.f = g.p₄

/-- Determinant of the reduced angular Jacobian. -/
def netDet (g : Grid) (x : State) : ℝ :=
  lap (g.a * x.p.c) (g.b * x.q.c) (g.c * x.r.c)
    (g.d * cosineDiff x.p x.q) (g.e * cosineDiff x.p x.r)
    (g.f * cosineDiff x.q x.r)

def nominal : Grid := ⟨930, 930, 930, 902, 900, 898, 1, 1, 1⟩

abbrev Solution := Solves nominal
abbrev jacobian := netDet nominal

/-! ## The certificate

Put x = K tan(θ₃/2). The polynomials Cᵢ, Sᵢ supply numerators for
the coordinates with common denominator D. Each of the six residuals
is a multiple of F. We check signs on twenty disjoint unit intervals.
-/

namespace Cert
abbrev P := List Int

def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (n : Int) (p : P) := p.map (n * ·)
def sub (p q : P) := add p (scale (-1) q)
def mul : P → P → P
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

def K : Int := 10^10

-- Coefficients in ascending order. Replace p(t) by K^n p(x/K), n = length - 1.
def lift (p : P) := (p.reverse.zipIdx.map fun (a, i) => a*K^i).reverse

def F : P := lift
  [-5379470058733926207690121, 20177035075217804557273788380, -23803530241983246149672044339926,
  9158940626330220395337455920072500, -135272728627637990999043514147524773,
  -19217667772464835411776507962207360, 4183910205148427077062496035340675832,
  -10091443327013418058758237227941600, -9287035292328042831523912716338917506,
  -2018701188182723223467765479338920, 3760716018245663685690561596463835388,
  -21480412337040093766236602336967320, -56035572393320612343032282831377506,
  -1167126060403070536069788905418400, 244704679488535120931311642483832,
  9422981801784033130800299280640, -258600401578469374331559462773,
  -17211897313456831829892071700, -216778056831927591967339926, 8639986185248380307780,
  60710713212120287879]
def d : P := lift
  [-16836710663692800, -11904526799024065399191184, 11162791276902216326063900780,
  -72200708734676623759467184, -9755576001019774252932680700, -38692075473736342422183232,
  2273341639969455483142610840, -16612688133621514827459232, -16714621209627305752159800,
  -179843596727373651411184, 26744851811279828688380, 565078124694621740816, 65595743205300]
def C₂ : P := lift
  [-3998979130945698754955836, 7499590534349919209526346240, -3518097249373767818677928302351,
  17423226185732071745228968600, 3009798503256481021395327915488,
  3575711373123366582781557814680, -688825314745296183625002351267,
  -1729255794196921081399092837200, 1117986436763813390904419132, -751309476803005941401488080,
  -366800551727754291292899813, 7658542653511355387188600, 291823791012463248093216,
  -7349211632031003352840, -92721739018902654569]
def S₂ : P := lift
  [5084686620435225600, -5964583454085754712215237, 9276345869139457405216545180,
  -3457147332266744354818402523484, -3604231951709747308229567556320,
  3041646618002987716004494927727, 1716495391321952642746146956940,
  -712077841621752296458916011632, 35762203188008983192392478240, 7328041333800211099183146857,
  42943204681646947836148980, -8278377604150028186450484, -127387819619375467675520,
  281983754509380835053, -9642574251179100]
def C₄ : P := lift
  [-4003535229820142352037681, 7508134974898840841455801540, -3518227643904668572066556771466,
  17436660699502738352508171800, 3024133635246986967830107513563,
  -3560067860084957890469900659620, -643284792010499739116991757382,
  1748093477851998622026268372400, -14079290211736992150590439483, 222078444268529900572990620,
  525237692777504480301355762, -676978965372641831864200, -511055140089778673228399,
  -7332735965597627452540, -92497303211536698914]
def starts : P :=
  [-19230432953893, -372348186571, -286653573107, -215660192222, -170894457725, -170823825536,
  -13928619988, -7380319932, -2151367777, 5376345, 10658600, 10670545, 805578269, 1313957857,
  7334703098, 14159341120, 89913114256, 151339471410, 182245714130, 18599994623654]

-- The common scale on D, Cᵢ and Sᵢ is K^14.
def r := mul [K*K, 0, 1] d
def D := scale 310 r
def C₃ := scale 310 (mul [K*K, 0, -1] d)
def S₃ := scale (620*K) (0::d)
def S₄ := sub r (add S₂ S₃)

def circle (c s : P) := sub (add (mul c c) (mul s s)) (mul D D)
def area (c s h k : P) := sub (mul s h) (mul c k)
def power (c s h k u v : P) (a b : Int) :=
  sub (add (scale 930 (mul s D)) (add (scale a (area c s h k)) (scale b (area c s u v)))) (mul D D)

-- Long division starts with the constant coefficient. The kernel checks the product.
def quotient : Nat → P → P
  | 0, _ | _, [] => []
  | k+1, a::p =>
    let b := a / F.head!
    b :: quotient k (sub (a::p) (scale b F)).tail

-- The residuals have degree at most 28 and F has degree 20.
abbrev multiple (p : P) := p = mul F (quotient 9 p)

theorem unit₂ : multiple (circle C₂ S₂) := by decide +kernel
theorem unit₃ : multiple (circle C₃ S₃) := by decide +kernel
theorem unit₄ : multiple (circle C₄ S₄) := by decide +kernel
theorem row₂ : multiple (power C₂ S₂ C₃ S₃ C₄ S₄ 902 900) := by decide +kernel
theorem row₃ : multiple (power C₃ S₃ C₂ S₂ C₄ S₄ 902 898) := by decide +kernel
theorem row₄ : multiple (power C₄ S₄ C₂ S₂ C₃ S₃ 900 898) := by decide +kernel

theorem projection : mul [0, 1] (add D C₃) = mul [K, 0, 0] S₃ := by decide +kernel

-- Enclose values on [n, n+1] by an integer center and a nonnegative error.
structure Box where
  c : Int
  r : Int

def exactZ (a : Int) : Box := ⟨a, 0⟩
instance : Add Box := ⟨fun a b => ⟨a.c+b.c, a.r+b.r⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.c-b.c, a.r+b.r⟩⟩
instance : Mul Box := ⟨fun a b =>
  ⟨a.c*b.c, (a.c.natAbs:Int)*b.r+(b.c.natAbs:Int)*a.r+a.r*b.r⟩⟩

def bound (n : Int) : P → Box
  | [] => exactZ 0
  | a::p => exactZ a + (⟨n, 1⟩ : Box) * bound n p

-- The following determinant is D⁶ times the angular determinant.
def jac {R : Type} [Add R] [Sub R] [Mul R] (z : Int → R) (w c s h k u v : R) :=
  lap (z 930*(w*c)) (z 930*(w*h)) (z 930*(w*u))
    (z 902*(c*h+s*k)) (z 900*(c*u+s*v)) (z 898*(h*u+k*v))

def boxJ (n : Int) :=
  let f := bound n
  jac exactZ (f D) (f C₂) (f S₂) (f C₃) (f S₃) (f C₄) (f S₄)

def away (a : Box) : Bool := decide (a.r < (a.c.natAbs:Int))
def atZ (n : Int) : P → Int
  | [] => 0
  | a::p => a+n*atZ n p

def lo (i : Fin 20) := starts[i.val]'i.isLt
def test (n : Int) : Bool :=
  decide (atZ n F * atZ (n+1) F < 0) && away (bound n D) &&
  away (bound n (add D C₃)) && away (boxJ n)

theorem ordered : ∀ i : Fin 19, lo i.castSucc + 1 ≤ lo i.succ := by decide +kernel
theorem passed : ∀ i : Fin 20, test (lo i) = true := by decide +kernel

/-! ## Interpreting the integer checks over ℝ -/

def ev (t : ℝ) : P → ℝ
  | [] => 0
  | a::p => (a:ℝ) + t * ev t p

lemma evalAdd (t : ℝ) (p q : P) :
    ev t (add p q) = ev t p + ev t q := by
  induction p generalizing q <;> cases q <;> simp_all [add, ev]
  ring

lemma evalScale (t : ℝ) (a : ℤ) (p : P) :
    ev t (scale a p) = a * ev t p := by
  induction p <;> simp_all [scale, ev]
  ring

lemma evalSub (t : ℝ) (p q : P) :
    ev t (sub p q) = ev t p - ev t q := by
  rw [sub, evalAdd, evalScale]
  simp [sub_eq_add_neg]

lemma evalMul (t : ℝ) (p q : P) :
    ev t (mul p q) = ev t p * ev t q := by
  induction p <;> simp_all [mul, evalAdd, evalScale, ev]
  ring

lemma evalInt (n : ℤ) (p : P) : ev n p = (atZ n p : ℝ) := by
  induction p <;> simp_all [ev, atZ]

-- Integer enclosures are sound over the reals.
def Holds (a : Box) (x : ℝ) := |x - a.c| ≤ a.r

variable {a b : Box} {x y : ℝ}

lemma exactH (v : ℤ) : Holds (exactZ v) v := by simp [Holds, exactZ]

lemma Holds.add (hx : Holds a x) (hy : Holds b y) : Holds (a + b) (x + y) := by
  change |x+y - ↑(a.c+b.c)| ≤ (↑(a.r+b.r) : ℝ)
  rw [Int.cast_add, Int.cast_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

lemma Holds.sub (hx : Holds a x) (hy : Holds b y) : Holds (a - b) (x - y) := by
  change |x-y - ↑(a.c-b.c)| ≤ (↑(a.r+b.r) : ℝ)
  rw [Int.cast_sub, Int.cast_add, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

lemma Holds.mul (hx : Holds a x) (hy : Holds b y) : Holds (a*b) (x*y) := by
  change |x*y - ↑(a.c*b.c)| ≤ (↑((a.c.natAbs:ℤ)*b.r+(b.c.natAbs:ℤ)*a.r+a.r*b.r) : ℝ)
  simp only [Int.natCast_natAbs, Int.cast_mul, Int.cast_add, Int.cast_abs]
  rw [show x*y-a.c*b.c = a.c*(y-b.c)+b.c*(x-a.c)+(x-a.c)*(y-b.c) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma Holds.ne (h : Holds a x) (ha : away a = true) : x ≠ 0 := by
  rintro rfl
  simp [Holds] at h
  have e := of_decide_eq_true ha
  rw [Int.natCast_natAbs] at e
  exact (not_lt_of_ge h) (by exact_mod_cast e)

lemma boundH {n : ℤ} (hx : Holds ⟨n, 1⟩ x) (p : P) : Holds (bound n p) (ev x p) := by
  induction p with
  | nil => simpa [ev, bound] using exactH 0
  | cons a p ih => exact (exactH a).add (hx.mul ih)

def valueJ (t : ℝ) :=
  let f := ev t
  jac (fun n => (n:ℝ)) (f D) (f C₂) (f S₂) (f C₃) (f S₃) (f C₄) (f S₄)

lemma jacH {n : ℤ} (hx : Holds ⟨n, 1⟩ x) : Holds (boxJ n) (valueJ x) := by
  dsimp only [valueJ, boxJ, jac, lap, symDet]
  with_reducible
    repeat' first | apply Holds.mul | apply Holds.add | apply Holds.sub | apply boundH hx | apply exactH

-- Recover the three unit vectors and the half-angle parameter.
def phaseAt (t : ℝ) (c s : P) : Phase := ⟨ev t c / ev t D, ev t s / ev t D⟩
def candidate (t : ℝ) : State :=
  ⟨phaseAt t C₂ S₂, phaseAt t C₃ S₃, phaseAt t C₄ S₄⟩

variable {t : ℝ}

lemma circleAt {c s : P} (ht : ev t F = 0) (hd : ev t D ≠ 0)
    (cert : multiple (circle c s)) : (phaseAt t c s).unit := by
  have h := congrArg (ev t) cert
  simp only [circle, evalSub, evalAdd, evalMul, ht, zero_mul] at h
  simp only [Phase.unit, phaseAt, div_mul_div_comm, ← add_div, sub_eq_zero.mp h,
    div_self (mul_ne_zero hd hd)]

lemma powerAt {c s c' s' c'' s'' : P} {u v : ℤ} (ht : ev t F = 0) (hd : ev t D ≠ 0)
    (cert : multiple (power c s c' s' c'' s'' u v)) :
    netPower (phaseAt t c s) (phaseAt t c' s') (phaseAt t c'' s'') 930 u v = 1 := by
  have h := congrArg (ev t) cert
  simp only [power, area, evalSub, evalAdd, evalScale, evalMul, ht, zero_mul] at h
  push_cast at h
  apply mul_right_cancel₀ (mul_ne_zero hd hd)
  rw [one_mul]
  refine Eq.trans ?_ (sub_eq_zero.mp h)
  simp only [netPower, sineDiff, phaseAt]
  field_simp
  ring

lemma solves (ht : ev t F = 0) (hd : ev t D ≠ 0) : Solution (candidate t) := by
  refine ⟨circleAt ht hd unit₂, circleAt ht hd unit₃, circleAt ht hd unit₄, ?_, ?_, ?_⟩
  · simpa only [Int.cast_ofNat] using powerAt ht hd row₂
  · simpa only [Int.cast_ofNat] using powerAt ht hd row₃
  · simpa only [Int.cast_ofNat] using powerAt ht hd row₄

def parameter (y : State) := (K:ℝ) * y.q.s / (1 + y.q.c)

lemma recover (hd : ev t D ≠ 0) (hp : ev t (add D C₃) ≠ 0) : parameter (candidate t) = t := by
  have h := congrArg (ev t) projection
  simp only [evalMul, evalAdd, ev, Int.cast_zero, Int.cast_one, mul_zero, add_zero, zero_add, mul_one] at h
  rw [evalAdd] at hp
  change (K:ℝ) * (ev t S₃ / ev t D) / (1 + ev t C₃ / ev t D) = t
  rw [← mul_div_assoc, ← h, ← div_self hd, ← add_div, div_div_div_cancel_right₀ hd,
    mul_div_cancel_right₀ _ hp]

lemma lapScale (a b c d e f u : ℝ) :
    lap (u*a) (u*b) (u*c) (u*d) (u*e) (u*f) = u^3 * lap a b c d e f := by
  unfold lap symDet
  ring

lemma regular (hd : ev t D ≠ 0) (hj : valueJ t ≠ 0) : jacobian (candidate t) ≠ 0 := by
  have s : valueJ t = ((ev t D)^2)^3 * jacobian (candidate t) := by
    simp only [valueJ, jac, jacobian, netDet, nominal, candidate, cosineDiff, phaseAt, Int.cast_ofNat]
    rw [← lapScale]
    congr 1 <;> field_simp <;> ring
  exact fun h => hj (by rw [s, h, mul_zero])

-- Turn the twenty sign changes into twenty distinct regular states.
lemma evalContinuous (p : P) : Continuous fun t => ev t p := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

lemma rootBetween (n : ℤ) (p : P) (h : atZ n p * atZ (n+1) p < 0) :
    ∃ t : ℝ, t ∈ Set.Ioo (n:ℝ) (↑(n+1:ℤ)) ∧ ev t p = 0 := by
  have hl : (n:ℝ) ≤ ↑(n+1:ℤ) := by simp
  rcases mul_neg_iff.mp h with e | e
  · apply intermediate_value_Ioo' hl (evalContinuous p).continuousOn
    rw [Set.mem_Ioo, evalInt, evalInt]
    exact_mod_cast And.intro e.2 e.1
  · apply intermediate_value_Ioo hl (evalContinuous p).continuousOn
    rw [Set.mem_Ioo, evalInt, evalInt]
    exact_mod_cast e

lemma inInterval (n : ℤ) (h : test n = true) :
    ∃ t : ℝ, t ∈ Set.Ioo (n:ℝ) (↑(n+1:ℤ)) ∧ parameter (candidate t) = t ∧
      Solution (candidate t) ∧ jacobian (candidate t) ≠ 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hd⟩, hp⟩, hj⟩ := h
  obtain ⟨t, ht, hf⟩ := rootBetween n F hs
  have hx : Holds ⟨n, 1⟩ t := by
    simp [Set.mem_Ioo] at ht
    simp [Holds, abs_le]
    constructor <;> linarith
  have hn := (boundH hx D).ne hd
  exact ⟨t, ht, recover hn ((boundH hx _).ne hp), solves hf hn, regular hn ((jacH hx).ne hj)⟩

end Cert

open Cert in
theorem atLeastTwenty :
    ∃ x : Fin 20 → State, Function.Injective x ∧ ∀ i, Solution (x i) ∧ jacobian (x i) ≠ 0 := by
  let h (i : Fin 20) := inInterval (lo i) (passed i)
  let t i := (h i).choose
  have ht (i : Fin 20) := (h i).choose_spec
  have mono : StrictMono t := by
    apply (Fin.strictMono_iff_lt_succ (n := 19)).mpr
    intro i
    exact lt_of_lt_of_le (ht i.castSucc).1.2
      (le_trans (Int.cast_le.mpr (ordered i)) (ht i.succ).1.1.le)
  refine ⟨fun i => candidate (t i), ?_, fun i => (ht i).2.2⟩
  intro i j he
  exact mono.injective ((ht i).2.1.symm.trans ((congrArg parameter he).trans (ht j).2.1))

/-! ## A determinant that separates solutions

For fixed x, the edge expression `pol` is affine in the phases of u.
The resulting determinant vanishes off the diagonal and equals eight
times the Jacobian determinant on the diagonal.
-/

def z (x : Phase) : ℂ := ⟨x.c, x.s⟩
def iz (x : Phase) : ℂ := ⟨x.c, -x.s⟩
def ref : Phase := ⟨1, 0⟩

theorem invPhase (x : Phase) (h : x.unit) : z x * iz x = 1 := by
  apply Complex.ext
  · simpa [z, iz, Phase.unit] using h
  · simp [z, iz]
    ring

def gap (x u : Phase) := z x * iz u - 1

lemma equalOfGap (x u : Phase) (hu : u.unit) (h : gap x u = 0) : x = u := by
  unfold gap at h
  have hh : z x = z u := by
    calc
      z x = z x * (z u * iz u) := by rw [invPhase u hu, mul_one]
      _ = z u * (z x * iz u) := by ring
      _ = z u := by rw [sub_eq_zero.mp h, mul_one]
  cases x
  cases u
  simpa [z] using hh

def pol (x y u v : Phase) : ℂ := z u * iz y + z v * iz x

lemma edgeDifference (x y u v : Phase) (hx : x.unit) (hy : y.unit)
    (hu : u.unit) (hv : v.unit) :
    pol x y u v * (gap x u - gap y v) =
      2 * Complex.I * ((sineDiff x y : ℂ) - (sineDiff u v : ℂ)) := by
  calc
    _ = (z x * iz y - z y * iz x) - (z u * iz v - z v * iz u) := by
      unfold pol gap
      linear_combination
        (z x * iz y) * (invPhase u hu) - (z u * iz v) * (invPhase y hy) +
        (z v * iz u) * (invPhase x hx) - (z y * iz x) * (invPhase v hv)
    _ = _ := by
      apply Complex.ext <;> simp [sineDiff, z, iz] <;> ring

lemma polSelf (x y : Phase) : pol x y x y = 2 * (cosineDiff x y : ℂ) := by
  apply Complex.ext <;> simp [pol, z, iz, cosineDiff] <;> ring

lemma polFlip (x y u v : Phase) : pol x y u v = pol y x v u := add_comm _ _

lemma mismatchRow (x y w u v r : Phase) (l a b p : ℝ)
    (hx : x.unit) (hy : y.unit) (hw : w.unit)
    (hu : u.unit) (hv : v.unit) (hr : r.unit)
    (h : netPower x y w l a b = p) (k : netPower u v r l a b = p) :
    ((l:ℂ) * pol x ref u ref + (↑a * pol x y u v + ↑b * pol x w u r)) * gap x u -
       ↑a * pol x y u v * gap y v - ↑b * pol x w u r * gap w r = 0 := by
  have h0 : ref.unit := by simp [ref, Phase.unit]
  have g0 : gap ref ref = 0 := sub_eq_zero.mpr (invPhase ref h0)
  have s0 (t : Phase) : sineDiff t ref = t.s := by simp [sineDiff, ref]
  calc
    _ = (l:ℂ) * (pol x ref u ref * (gap x u - gap ref ref)) +
        (a:ℂ) * (pol x y u v * (gap x u - gap y v)) +
        (b:ℂ) * (pol x w u r * (gap x u - gap w r)) := by rw [g0]; ring
    _ = 2 * Complex.I * ((netPower x y w l a b : ℂ) - (netPower u v r l a b : ℂ)) := by
      rw [edgeDifference _ _ _ _ hx h0 hu h0, edgeDifference _ _ _ _ hx hy hu hv,
        edgeDifference _ _ _ _ hx hw hu hr, s0, s0]
      unfold netPower
      push_cast
      ring
    _ = 0 := by rw [h, k, sub_self, mul_zero]

def kernel (g : Grid) (x u : State) : ℂ :=
  lap ((g.a:ℂ) * pol x.p ref u.p ref) ((g.b:ℂ) * pol x.q ref u.q ref) ((g.c:ℂ) * pol x.r ref u.r ref)
    ((g.d:ℂ) * pol x.p x.q u.p u.q) ((g.e:ℂ) * pol x.p x.r u.p u.r) ((g.f:ℂ) * pol x.q x.r u.q u.r)

theorem kernelSelf (g : Grid) (x : State) : kernel g x x = 8 * (netDet g x : ℂ) := by
  unfold kernel netDet
  simp only [polSelf]
  have rc (p : Phase) : cosineDiff p ref = p.c := by simp [cosineDiff, ref]
  rw [rc, rc, rc]
  unfold lap symDet
  push_cast
  ring

private lemma detZero (a b c d e f u v w : ℂ)
    (h₁ : a*u-d*v-e*w=0) (h₂ : b*v-d*u-f*w=0) (h₃ : c*w-e*u-f*v=0)
    (hn : ¬(u=0 ∧ v=0 ∧ w=0)) : symDet a b c d e f = 0 := by
  unfold symDet
  by_contra h
  apply hn
  refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ h <;> rw [mul_zero]
  · linear_combination (b*c-f*f)*h₁ + (d*c+e*f)*h₂ + (e*b+d*f)*h₃
  · linear_combination (d*c+e*f)*h₁ + (a*c-e*e)*h₂ + (a*f+d*e)*h₃
  · linear_combination (e*b+d*f)*h₁ + (a*f+d*e)*h₂ + (a*b-d*d)*h₃

theorem kernelOther {g : Grid} {x u : State} (hx : Solves g x) (hu : Solves g u)
    (hne : x ≠ u) : kernel g x u = 0 := by
  obtain ⟨xp, xq, xr, p, q, r⟩ := hx
  obtain ⟨up, uq, ur, p', q', r'⟩ := hu
  have h1 := mismatchRow _ _ _ _ _ _ _ _ _ _ xp xq xr up uq ur p p'
  have h2 := mismatchRow _ _ _ _ _ _ _ _ _ _ xq xp xr uq up ur q q'
  have h3 := mismatchRow _ _ _ _ _ _ _ _ _ _ xr xp xq ur up uq r r'
  rw [polFlip x.q x.p] at h2
  rw [polFlip x.r x.p, polFlip x.r x.q] at h3
  unfold kernel lap
  apply detZero _ _ _ _ _ _ _ _ _ h1 h2 h3
  rintro ⟨a, b, c⟩
  apply hne
  cases x
  cases u
  congr 1
  · exact equalOfGap _ _ up a
  · exact equalOfGap _ _ uq b
  · exact equalOfGap _ _ ur c

/-! ## Cubic interpolation in three variables -/

-- Group triples of indices from 0, 1, 2, 3 by the multiplicities 3, 2+1, 1+1+1.
def triples (a : Fin 4 → ℂ) (b : Fin 4 → Fin 4 → ℂ) (c : Fin 4 → Fin 4 → Fin 4 → ℂ) :=
  ![a 0, b 0 1, b 0 2, b 0 3, b 1 0, c 0 1 2, c 0 1 3, b 2 0, c 0 2 3, b 3 0,
    a 1, b 1 2, b 1 3, b 2 1, c 1 2 3, b 3 1, a 2, b 2 3, b 3 2, a 3]

def monomial (y : State) : Fin 20 → ℂ :=
  let w := ![(1:ℂ), z y.p, z y.q, z y.r]
  triples (fun i => w i ^ 3) (fun i j => w i ^ 2 * w j) (fun i j k => w i * w j * w k)

def LinearForm (f : State → ℂ) : Prop :=
  ∃ a : Fin 4 → ℂ, ∀ y, f y = a 0 + a 1 * z y.p + a 2 * z y.q + a 3 * z y.r

def Cubic (f : State → ℂ) : Prop :=
  ∃ a : Fin 20 → ℂ, ∀ y, ∑ i, a i * monomial y i = f y

theorem LinearForm.add {f g : State → ℂ} (hf : LinearForm f) (hg : LinearForm g) :
    LinearForm (fun y => f y + g y) := by
  obtain ⟨a, h⟩ := hf
  obtain ⟨b, k⟩ := hg
  refine ⟨fun i => a i + b i, fun y => ?_⟩
  simp only [h, k]
  ring

theorem Cubic.add {f g : State → ℂ} (hf : Cubic f) (hg : Cubic g) :
    Cubic (fun y => f y + g y) := by
  obtain ⟨a, h⟩ := hf
  obtain ⟨b, k⟩ := hg
  refine ⟨fun i => a i + b i, fun y => ?_⟩
  simp only [add_mul, Finset.sum_add_distrib, h, k]

theorem Cubic.sub {f g : State → ℂ} (hf : Cubic f) (hg : Cubic g) :
    Cubic (fun y => f y - g y) := by
  obtain ⟨a, h⟩ := hf
  obtain ⟨b, k⟩ := hg
  refine ⟨fun i => a i - b i, fun y => ?_⟩
  simp only [sub_mul, Finset.sum_sub_distrib, h, k]

/-- Group the 64 terms of a product of three affine linear forms by monomial. -/
lemma triple {f g h : State → ℂ} (hf : LinearForm f) (hg : LinearForm g)
    (hh : LinearForm h) : Cubic (fun y => f y * g y * h y) := by
  obtain ⟨a, fa⟩ := hf
  obtain ⟨b, gb⟩ := hg
  obtain ⟨c, hc⟩ := hh
  let t (i j k : Fin 4) := a i * b j * c k
  let rot i j k := t i j k + t j k i + t k i j
  refine ⟨triples (fun i => t i i i) (fun i j => rot i i j)
    (fun i j k => rot i j k + rot i k j), fun y => ?_⟩
  simp only [fa, gb, hc, t, rot, monomial, triples, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val]
  ring

lemma lapCubic {a b c d e f : State → ℂ} (ha : LinearForm a) (hb : LinearForm b)
    (hc : LinearForm c) (hd : LinearForm d) (he : LinearForm e) (hf : LinearForm f) :
    Cubic (fun y => lap (a y) (b y) (c y) (d y) (e y) (f y)) := by
  have x := ha.add (hd.add he)
  have y := hb.add (hd.add hf)
  have w := hc.add (he.add hf)
  have p := ((triple x y w).sub (triple x hf hf)).sub
    ((triple hd hd w).add (triple hd he hf))
  have q := p.sub ((triple he he y).add (triple he hd hf))
  simpa only [lap, symDet, mul_sub, mul_add, ← mul_assoc] using q

theorem kernelCubic (g : Grid) (x : State) : Cubic (kernel g x) := by
  have h₁ : z ref = 1 := rfl
  have h₂ : iz ref = 1 := by apply Complex.ext <;> simp [iz, ref]
  unfold kernel
  refine lapCubic ⟨![g.a * iz x.p, g.a, 0, 0], ?_⟩ ⟨![g.b * iz x.q, 0, g.b, 0], ?_⟩
    ⟨![g.c * iz x.r, 0, 0, g.c], ?_⟩ ⟨![0, g.d * iz x.q, g.d * iz x.p, 0], ?_⟩
    ⟨![0, g.e * iz x.r, 0, g.e * iz x.p], ?_⟩ ⟨![0, 0, g.f * iz x.r, g.f * iz x.q], ?_⟩
  all_goals
    intro y
    simp only [pol, h₁, h₂, Matrix.cons_val]
    ring

/-- If twenty different regular states exist, there are no additional states,
    even singular ones. The coefficient matrix times the evaluation matrix
    is the identity. A further solution would be a nonzero kernel vector. -/
theorem exhaustive (g : Grid) (x : Fin 20 → State) (hi : Function.Injective x)
    (hs : ∀ i, Solves g (x i) ∧ netDet g (x i) ≠ 0)
    (y : State) (hy : Solves g y) : ∃ i, x i = y := by
  let L : Matrix (Fin 20) (Fin 20) ℂ := fun i j =>
    Classical.choose (kernelCubic g (x i)) j / kernel g (x i) (x i)
  let M : Matrix (Fin 20) (Fin 20) ℂ := fun j i => monomial (x i) j
  have evalL (i : Fin 20) (v : State) :
      ∑ j, L i j * monomial v j = kernel g (x i) v / kernel g (x i) (x i) := by
    simp only [L, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Classical.choose_spec (kernelCubic g (x i))]
  have prod : L * M = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ k, L i k * monomial (x j) k = _
    rw [evalL]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, div_self]
      rw [kernelSelf]
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (hs i).2)
    · rw [if_neg hij, kernelOther (hs i).1 (hs j).1 (fun h => hij (hi h)), zero_div]
  classical
  by_contra hn
  have hnull : L *ᵥ monomial y = 0 := by
    funext i
    change ∑ k, L i k * monomial y k = 0
    rw [evalL, kernelOther (hs i).1 hy (fun he => hn ⟨i, he⟩), zero_div]
  have zero : monomial y = 0 := by
    rw [← Matrix.one_mulVec (monomial y), ← Matrix.mul_eq_one_comm.mp prod,
      ← Matrix.mulVec_mulVec, hnull, Matrix.mulVec_zero]
  have bad : (1:ℂ)^3 = 0 := congrFun zero (0 : Fin 20)
  norm_num at bad

/-- No list of twenty-one distinct solutions can have even the first twenty
    regular. Applies also to singular networks and disconnected graphs. -/
theorem noTwentyOne (g : Grid) (x : Fin 21 → State) (hi : Function.Injective x)
    (hs : ∀ i, Solves g (x i))
    (hr : ∀ i : Fin 20, netDet g (x i.castSucc) ≠ 0) : False := by
  obtain ⟨i, h⟩ := exhaustive g (x ∘ Fin.castSucc) (hi.comp (Fin.castSucc_injective 20))
    (fun i => ⟨hs _, hr i⟩) (x (Fin.last 20)) (hs _)
  exact Fin.castSucc_ne_last i (hi h)

/-- The positive network has exactly twenty real states, all regular. -/
theorem exactlyTwenty :
    ∃ x : Fin 20 → State, Function.Injective x ∧
      (∀ y : State, Solution y ↔ ∃ i, x i = y) ∧
      (∀ y : State, Solution y → jacobian y ≠ 0) := by
  obtain ⟨x, hi, hs⟩ := atLeastTwenty
  refine ⟨x, hi, fun y => ⟨exhaustive nominal x hi hs y, ?_⟩, ?_⟩
  · rintro ⟨i, rfl⟩
    exact (hs i).1
  · intro y hy
    obtain ⟨i, rfl⟩ := exhaustive nominal x hi hs y hy
    exact (hs i).2

#print axioms exactlyTwenty
#print axioms noTwentyOne

end FourBus
