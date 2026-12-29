import GridFault.Geometry.Mesh
import GridFault.Regions

/-!
# Global slope ordering by deformation
-/

noncomputable section

/- An equality would propagate to the left and down to two distinct slopes. -/
namespace Fault.Slope

namespace Stage

variable {w h i j : ℕ} {M : Mesh} (F : Stage w h M)
include F

theorem floor_left (a : i < w) : 0 < M.g i h (M.s i h) := by
  have u : 0 ≤ M.g (i + 1) h (M.s i h) := F.weak (by unfold Test; omega)
  rw [Mesh.g, F.low _ a, mul_one] at u
  rw [Mesh.g, F.low _ a.le, mul_one]
  exact sub_pos.mpr ((F.ordered _ a).trans_le (sub_nonneg.mp u))

theorem floor_in (a : i + 1 < w) : 0 < M.g (i + 1) h (M.s i h) := by
  have u := F.floor_left a
  by_contra! h'
  have z := le_antisymm h' (F.weak (by unfold Test; omega))
  have hx : 0 < M.x (i + 1) h := by rw [F.low _ a.le]; exact zero_lt_one
  have eq := le_antisymm (F.down a le_rfl (.inl z)) (Mesh.le_slope hx z u.le)
  exact u.ne' (by rw [eq, z])

theorem first (b : j ≤ h) : 0 < M.g 0 j (M.s 0 j) := by
  refine Nat.decreasingInduction (motive := fun k _ => 0 < M.g 0 k (M.s 0 k))
    ?_ (F.floor_left F.width) b
  · intro j hj ih
    by_contra! h'
    have L := box F.weak F.width hj
    have z := F.tl F.width hj (F.leftX j hj) (le_antisymm h' L.tl)
    exact (not_lt_of_ge (F.left j hj (by rw [z.1, z.2.1]))) ih

theorem no_flat (a : i < w) (b : j < h) : ¬ Flat M i j := by
  induction i with
  | zero => exact fun z => (F.first b.le).ne' z.2.1
  | succ i ih => exact fun z => ih (by omega) (F.move_left a b z)

theorem at_right (b : j < h) (z : M.g w j (M.s (w - 1) (j + 1)) = 0) : False := by
  have a := F.width
  have one : w - 1 + 1 = w := by omega
  have z' := (F.right _ b).mp z
  have cases : 0 < M.x w j ∨ M.x w (j + 1) < 0 := by
    rcases F.rightXY with r | r
    · exact .inl (r _ b.le)
    have h₁ : M.s (w - 1) (j + 1) * M.x w j < 0 :=
      lt_of_eq_of_lt (sub_eq_zero.mp z) (r _ b.le)
    have h₂ : M.s (w - 1) (j + 1) * M.x w (j + 1) < 0 :=
      lt_of_eq_of_lt (sub_eq_zero.mp z') (r _ b)
    rcases mul_neg_iff.mp h₁ with ⟨hp, _⟩|⟨_, hp⟩
    · exact .inr (neg_of_mul_neg_right h₂ hp.le)
    · exact .inl hp
  rcases cases with n | n
  · exact F.no_flat (by omega : w - 1 < w) b
      (F.br (by omega) b (by rw [one]; exact n) (by rw [one]; exact z))
  have c : j + 1 < h := by
    by_contra! l
    rw [show j + 1 = h by omega, F.low _ le_rfl] at n
    exact (not_lt_of_ge zero_le_one) n
  exact F.no_flat (by omega : w - 1 < w) c
    (F.tr (by omega) c (by rw [one]; exact n) (by rw [one]; exact z'))

theorem strict : Strict w h M := by
  intro k l v u ht
  apply lt_of_le_of_ne (F.weak ht)
  intro hz
  have z := hz.symm
  obtain ⟨a, b, kc, lc⟩ := ht
  by_cases vl : v = 0
  · have eq : k = 0 := by omega
    subst v k
    rcases lc with rfl | le
    · exact (F.first b).ne' z
    · subst l
      exact (not_lt_of_ge (F.left _ b z)) (F.first b)
  by_cases vr : v = w
  · have eq : k = w - 1 := by omega
    subst k v
    rcases lc with rfl | le
    · cases u with
      | zero => exact F.corner.ne' z
      | succ j => exact F.at_right b ((F.right j b).mpr z)
    · subst l
      exact F.at_right b z
  obtain ⟨i, rfl⟩ : ∃ i, v = i + 1 := ⟨v - 1, by omega⟩
  have r : i + 1 < w := by omega
  rcases eq_or_lt_of_le (show u ≤ h by omega) with rfl | d
  · have q : l = u := by omega
    subst l
    rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl
    · exact (F.floor_in r).ne' z
    · exact (F.floor_left r).ne' z
  · apply F.no_flat (by omega : i < w) d
    apply F.inside r d
    rcases (show k = i ∨ k = i + 1 by omega) with rfl | rfl <;>
      rcases lc with rfl | t <;> try subst l
    all_goals simp [z]

end Stage

end Fault.Slope

/- An affine deformation cannot leave the strict inequalities if every
weak state with positive parameter is regular. -/
namespace Fault.Slope

theorem first_zero {I : Type} [Fintype I] (f : ℝ → I → ℝ)
    (lin : ∀ t i, f t i = (1 - t)* f 0 i + t * f 1 i)
    (base : ∀ i, 0 < f 0 i)
    (step : ∀ t, 0 < t → t ≤ 1 → (∀ i, 0 ≤ f t i) → ∀ i, 0 < f t i) :
    ∀ i, 0 < f 1 i := by
  intro k
  by_contra! h
  let u (i) := f 1 i / f 0 i
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ u ⟨k, Finset.mem_univ _⟩
  have neg : u r ≤ 0 := (hr k (Finset.mem_univ k)).trans (div_nonpos_of_nonpos_of_nonneg h (base k).le)
  have q : 0 < 1 - u r := by linarith
  let t := 1 / (1 - u r)
  have eq (i) : f t i = (f 1 i - u r * f 0 i) / (1 - u r) := by
    rw [lin t i]
    unfold t
    field_simp
    ring
  have wk (i) : 0 ≤ f t i := by
    rw [eq]
    exact div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (base i)).mp (hr i (Finset.mem_univ i)))) q.le
  have p := step t (div_pos zero_lt_one q) ((div_le_one q).mpr (by linarith)) wk r
  rw [eq, show u r * f 0 r = f 1 r from div_mul_cancel₀ _ (base r).ne',
    sub_self, zero_div] at p
  exact lt_irrefl _ p

/-- All four local inequalities stay strict along the interpolation. -/
theorem preserve {w h : ℕ} (M : ℝ → Mesh)
    (base : Strict w h (M 0))
    (reg : ∀ t, 0 < t → t ≤ 1 → Regular w h (M t))
    (lin : ∀ t i j a b, Test w h i j a b →
      (M t).g a b ((M t).s i j) =
        (1 - t) * (M 0).g a b ((M 0).s i j) + t * (M 1).g a b ((M 1).s i j)) :
    Strict w h (M 1) := by
  classical
  let I := {p : Fin w × Fin (h + 1) × Fin (w + 1) × Fin (h + 1) //
    Test w h p.1 p.2.1 p.2.2.1 p.2.2.2}
  let f (t : ℝ) (z : I) := (M t).g z.val.2.2.1 z.val.2.2.2
    ((M t).s z.val.1 z.val.2.1)
  have co (P : ℝ → Prop) (t) (q : ∀ z, P (f t z)) : Cone w h (M t) P := by
    intro i j a b hz
    have h' := hz
    unfold Test at h'
    exact q ⟨(⟨i, by omega⟩, ⟨j, by omega⟩, ⟨a, by omega⟩, ⟨b, by omega⟩), hz⟩
  apply co
  refine first_zero f (fun t i => lin t _ _ _ _ i.property) (fun i => base i.property) ?_
  intro t ht le wk i
  have st : Stage w h (M t) := ⟨reg t ht le, co _ _ wk⟩
  exact st.strict i.property

/- Affine interpolation preserves the linear balance conditions. -/

variable {w h i j : ℕ} {W X Y : Array2} {r : ℕ → ℝ}

def mix (t a b : ℝ) := (1 - t) * a + t * b
def blend (t : ℝ) (A B : Array2) : Array2 := fun i j => mix t (A i j) (B i j)
def edge (t : ℝ) (a b : ℕ → ℝ) := fun i => mix t (a i) (b i)

@[simp] theorem blend_zero (A B) : blend 0 A B = A := by ext; simp [blend, mix]
@[simp] theorem blend_one (A B) : blend 1 A B = B := by ext; simp [blend, mix]
@[simp] theorem edge_zero (a b) : edge 0 a b = a := by ext; simp [edge, mix]
@[simp] theorem edge_one (a b) : edge 1 a b = b := by ext; simp [edge, mix]

variable {t : ℝ} {Z : Array2} {s : ℕ → ℝ}

theorem mix_lt {a b c d : ℝ} (ht : 0 < t) (hl : t ≤ 1) (p : a ≤ b) (q : c < d) :
    mix t a c < mix t b d :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hl)) (mul_lt_mul_of_pos_left q ht)

theorem mix_neg {a b : ℝ} (ht : 0 < t) (hl : t ≤ 1) (p : a < 0) (q : b < 0) :
    mix t a b < 0 := by simpa [mix] using mix_lt ht hl p.le q

theorem dy_blend (i j) : dy (blend t Y Z) i j = mix t (dy Y i j) (dy Z i j) := by
  unfold dy blend mix
  ring

theorem linear_net (i j) :
    net w h W (blend t Y Z) (edge t r s) i j =
    mix t (net w h W Y r i j) (net w h W Z s i j) := by
  simp only [net, dx, dy, edge, blend, mix]
  split_ifs <;> ring

theorem convex (p : Balanced w h W X Y r) (q : Balanced w h W X Z s)
    (ht : 0 < t) (hl : t ≤ 1) :
    Balanced w h W X (blend t Y Z) (edge t r s) := by
  refine ⟨p.width, p.height, p.pos, ?_, ?_, ?_, ?_⟩
  · intro i j a b c
    obtain ⟨u, v⟩ := p.middle i j a b c
    exact ⟨u, by simp [linear_net, v, (q.middle i j a b c).2, mix]⟩
  · intro j a b
    obtain ⟨u, v⟩ := p.left j a b
    refine ⟨u, ?_⟩
    rw [linear_net, mix]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl) v) (mul_nonneg ht.le (q.left j a b).2)
  · intro j a b
    obtain ⟨u, v⟩ := p.right j a b
    exact ⟨u, by simp [linear_net, v, (q.right j a b).2, mix]⟩
  · rw [linear_net, dy_blend]
    rcases p.corner with ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases q.corner with ⟨f, g⟩ | ⟨f, g, k⟩
    · exact .inl ⟨a, mix_neg ht hl b g⟩
    · exact (f.ne a).elim
    · exact (a.ne f).elim
    · exact .inr ⟨a, by simp [b, g, mix], mix_neg ht hl c k⟩

/-- It suffices to establish the geometry before moving one probe, and
to check balance and the order of the lower boundary data afterwards. -/
theorem transport
    (p : Balanced w h W X Y r) (q : Balanced w h W X Z s)
    (base : Strict w h (chart h X Y r))
    (east : East w h X) (left : ∀ j, j < h → 0 < dy X 0 j)
    (right : (∀ j, j < h → 0 < dy X w j) ∨
      (r w < 0 ∧ s w < 0 ∧ ∀ j, j < h → dy Y w j < 0 ∧ dy Z w j < 0))
    (ord : ∀ i, i < w → r i ≤ r (i + 1) ∧ s i < s (i + 1)) :
    Injects w h X Z := by
  let M := fun t => chart h X (blend t Y Z) (edge t r s)
  have reg (t) (ht : 0 < t) (hl : t ≤ 1) : Regular w h (M t) := by
    apply regular (convex p q ht hl)
    refine ⟨east, fun i a => mix_lt ht hl (ord i a).1 (ord i a).2, left, ?_⟩
    rcases right with a | ⟨u, v, c⟩
    · exact .inl a
    refine .inr ⟨mix_neg ht hl u v, fun j b => ?_⟩
    rw [dy_blend]
    exact mix_neg ht hl (c j b).1 (c j b).2
  have fin := reg 1 zero_lt_one le_rfl
  have pos : Strict w h (M 1) := by
    refine preserve M (by simpa [M] using base) reg ?_
    intro t i j a b hz
    have h₀ := (east _ _ hz.1 hz.2.1).ne'
    simp only [M, blend_zero, blend_one, edge_zero, edge_one, Mesh.g, chart]
    simp only [dy_blend, dx, edge, blend, mix]
    split_ifs <;> ring
  simp only [M, blend_one, edge_one] at fin pos
  exact injects east pos fin

end Fault.Slope

/- Two affine versions of the same unperturbed diagram. -/
namespace Fault.Slope

structure Frame (w h : ℕ) (u v : Array2) : Prop where
  positive : ∀ i j, i ≤ w → j ≤ h → 0 < u i j ∧ 0 < v i j
  east : East w h u
  down : ∀ i j, i ≤ w → j < h → 0 < dy u i j
  right : ∀ i j, i < w → j ≤ h → v i j * u (i + 1) j < v (i + 1) j * u i j
  lower : ∀ i j, i ≤ w → j < h → v i (j + 1) * u i j < v i j * u i (j + 1)

def first (u v : Array2) : Array2 := fun i j => 1 + u i j + v i j
def second (u : Array2) : Array2 := fun i j => -(1 + u i j)

variable {w h : ℕ} {u v : Array2}

theorem left_column {X Y W : Array2} {r} (p : Balanced w h W X Y r)
    (e : East w h X) : ∀ j, j < h → 0 < dy X 0 j := by
  have q (k) (hk : k ≤ h) : 0 < (if k < h then dy X 0 k else 1) := by
    induction hk using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      have b := (p.left (j + 1) (by omega) hj).1
      have a := mul_pos (p.pos 0 (j + 1 + 1) (by omega) (by omega)) ih
      have c := mul_pos (p.pos 1 (j + 1) p.width (by omega)) (e 0 (j + 1) p.width hj)
      simp only [net, p.width, if_true, if_false, Nat.succ_ne_zero, sub_zero, one,
        Nat.add_sub_cancel] at b
      rw [if_pos hj]
      apply pos_of_mul_pos_right _ (p.pos 0 j (by omega) (by omega)).le
      linarith only [a, b, c]
  exact fun j hj => by simpa [hj] using q j hj.le

namespace Frame

variable (f : Frame w h u v)
include f

theorem ve : East w h v := by
  intro i j a b
  have p := f.positive _ _ a.le b
  have c := f.right i j a b
  have d := mul_pos p.2 (f.east _ _ a b)
  apply pos_of_mul_pos_left _ p.1.le
  unfold dx at *
  linarith only [c, d]

theorem east' : East w h (first u v) := by
  intro i j a b
  have p := f.east i j a b
  have q := f.ve i j a b
  unfold dx first at *
  linarith

/-- Compare the two incident slopes through the ratio v/u at the vertex. -/
theorem sign {i j k l} (e : Test w h i j k l) (b : l < h) :
    dy v k l * dx u i j < dy u k l * dx v i j := by
  obtain ⟨a, d, hx, hy⟩ := e
  have y := f.lower k l (by omega) b
  have x := f.right i j a d
  have q := (f.positive k j (by omega) d).1
  have p : dy v k l * u k j < dy u k l * v k j := by
    unfold dy
    rcases hy with rfl | rfl <;> linarith only [y]
  have r : dx u i j * v k j < dx v i j * u k j := by
    unfold dx
    rcases hx with rfl | rfl <;> linarith only [x]
  apply lt_of_mul_lt_mul_right _ q.le
  have m := mul_lt_mul_of_pos_right p (f.east i j a d)
  have n := mul_lt_mul_of_pos_right r (f.down k l (by omega) b)
  linarith only [m, n]

theorem base : Strict w h (chart h u v (fun _ => 0)) := by
  intro i j k l ht
  have p := f.east _ _ ht.1 ht.2.1
  have t := f.ve _ _ ht.1 ht.2.1
  simp only [Mesh.g, chart, sub_pos]
  split
  · rename_i b
    rw [div_mul_eq_mul_div, lt_div_iff₀ p, mul_comm (dx v i j)]
    exact f.sign ht b
  · rw [mul_one]
    exact div_pos t p

theorem base' : Strict w h (chart h (first u v) (second u) (fun _ => -1)) := by
  intro i j k l ht
  have p := f.east' _ _ ht.1 ht.2.1
  have t := f.ve _ _ ht.1 ht.2.1
  simp only [Mesh.g, chart, sub_pos]
  split
  · rename_i b
    rw [div_mul_eq_mul_div, lt_div_iff₀ p]
    have q := f.sign ht b
    unfold dx dy first second at *
    linarith only [q]
  · rw [mul_one, lt_div_iff₀ p]
    unfold dx first second at *
    linarith only [t]

end Frame

end Fault.Slope

/- Convert a difference equation on the rectangle to a balance law
for a ratio of two fields. -/
namespace Fault.Slope

def diffOp (w : ℕ) (F : Array2) (i j : ℕ) : ℝ :=
  4 * F i j - (if i = 0 then 0 else F (i - 1) j) -
    (if i < w then F (i + 1) j else 0) -
    (if j = 0 then F i j else F i (j - 1)) - F i (j + 1)

def weights (h : ℕ) (H V : Array2) : Array2 :=
  fun i j => if j ≤ h then H i j else V i j

variable {w h i j : ℕ} {H V F X : Array2} {r : ℕ → ℝ}

theorem normalized
    (a : i ≤ w) (b : j ≤ h)
    (val : ∀ i j, i ≤ w → j ≤ h → H i j * X i j = F i j)
    (zero : H i (h + 1) = 0) (low : V i (h + 1) * r i = F i (h + 1)) :
    net w h (weights h H V) X r i j = X i j * diffOp w H i j - diffOp w F i j := by
  let W := weights h H V
  have east : (if i < w then W (i + 1) j * dx X i j else 0) =
      if i < w then F (i + 1) j - H (i + 1) j * X i j else 0 := by
    split
    · rename_i e
      simp only [W, weights, if_pos b, dx, mul_sub, val _ _ e b]
    · rfl
  have west : (if i = 0 then 0 else W (i - 1) j * dx X (i - 1) j) =
      if i = 0 then 0 else H (i - 1) j * X i j - F (i - 1) j := by
    split
    · rfl
    · simp only [W, weights, if_pos b, dx, show i - 1 + 1 = i by omega, mul_sub, val (i - 1) j (by omega) b]
  have north : (if j = 0 then 0 else W i (j - 1) * dy X i (j - 1)) =
      if j = 0 then 0 else H i (j - 1) * X i j - F i (j - 1) := by
    split
    · rfl
    · simp only [W, weights, if_pos (show j - 1 ≤ h by omega), dy, show j - 1 + 1 = j by omega,
        mul_sub, val i (j - 1) a (by omega)]
  have south : W i (j + 1) * (if j < h then dy X i j else r i) =
      F i (j + 1) - H i (j + 1) * X i j := by
    rcases b.eq_or_lt with rfl | l
    · simp [W, weights, low, zero]
    · simp only [W, weights, if_pos l, if_pos (show j + 1 ≤ h from l), dy, mul_sub, val _ _ a l]
  rw [net, east, west, south, north]
  have c := val i j a b
  unfold diffOp
  split_ifs <;> linarith only [c]

theorem diff_plus (w : ℕ) (f g : Array2) (i j) :
    diffOp w (fun x y => f x y + g x y) i j = diffOp w f i j + diffOp w g i j := by
  simp only [diffOp]
  split_ifs <;> ring

theorem diff_neg (w : ℕ) (f : Array2) (i j) :
    diffOp w (fun x y => -f x y) i j = -diffOp w f i j := by
  simp only [diffOp]
  split_ifs <;> ring

end Fault.Slope

/- The four boundary loads used by the two deformations. -/
namespace Fault.Slope

def loadAt (w i j : ℕ) (a b : ℝ) :=
  if i = w ∧ j = 0 then a else if i = 0 ∧ j = 1 then b else 0

def Load (w h : ℕ) (W X : Array2) (r : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ i j, i ≤ w → j ≤ h → (i ≠ 0 ∨ j ≠ 0) → net w h W X r i j = loadAt w i j a b

def Source (w h : ℕ) (F : Array2) (a b : ℝ) : Prop :=
  ∀ i j, i ≤ w → j ≤ h → (i ≠ 0 ∨ j ≠ 0) → diffOp w F i j = loadAt w i j a b

variable {w h : ℕ} {H V K W X Y F : Array2} {r : ℕ → ℝ} {a b c d : ℝ}

theorem Source.add (u : Source w h H a b) (v : Source w h V c d) :
    Source w h (fun i j => H i j + V i j) (a + c) (b + d) := by
  intro i j e f g
  rw [diff_plus, u _ _ e f g, v _ _ e f g]
  unfold loadAt
  split_ifs <;> simp

theorem Source.neg (u : Source w h H a b) :
    Source w h (fun i j => -H i j) (-a) (-b) := by
  intro i j e f g
  rw [diff_neg, u _ _ e f g]
  unfold loadAt
  split_ifs <;> simp

structure Domain (w h : ℕ) (H V : Array2) : Prop where
  width : 0 < w
  height : 0 < h
  pos : ∀ i j, i ≤ w → j ≤ h → 0 < H i j
  lower : ∀ i, i ≤ w → 0 < V i (h + 1)
  zero : ∀ i, i ≤ w → H i (h + 1) = 0
  source : Source w h H 0 0

theorem Domain.load (p : Domain w h H V) (u : Source w h F a b)
    (val : ∀ i j, i ≤ w → j ≤ h → H i j * X i j = F i j)
    (low : ∀ i, i ≤ w → V i (h + 1) * r i = F i (h + 1)) :
    Load w h (weights h H V) X r (-a) (-b) := by
  intro i j e f g
  rw [normalized e f val (p.zero _ e) (low _ e), p.source _ _ e f g, u _ _ e f g]
  unfold loadAt
  split_ifs <;> simp

theorem Domain.balanced (p : Domain w h H V)
    (u : Load w h (weights h H V) X one a 0)
    (v : Load w h (weights h H V) Y r b c)
    (hc : 0 ≤ c) (corner : a = 0 ∧ b < 0 ∨ a < 0 ∧ b = 0 ∧ dy Y w 0 < 0) :
    Balanced w h (weights h H V) X Y r := by
  have nw := p.width
  refine ⟨nw, p.height, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j l e
    unfold weights
    split
    · exact p.pos _ _ l (by assumption)
    · rw [show j = h + 1 by omega]
      exact p.lower _ l
  · intro i j e f g
    rw [u _ _ f.le g (.inl e.ne'), v _ _ f.le g (.inl e.ne')]
    simp [loadAt, e.ne', f.ne]
  · intro j e f
    rw [u _ _ (Nat.zero_le w) f (.inr e.ne'), v _ _ (Nat.zero_le w) f (.inr e.ne')]
    simp only [loadAt, e.ne', and_false, if_false, true_and]
    split <;> simp [hc]
  · intro j e f
    rw [u _ _ le_rfl f (.inr e.ne'), v _ _ le_rfl f (.inr e.ne')]
    simp [loadAt, e.ne', nw.ne']
  · rw [u _ _ le_rfl (Nat.zero_le h) (.inl nw.ne'),
        v _ _ le_rfl (Nat.zero_le h) (.inl nw.ne')]
    simpa only [loadAt, if_true, and_self] using corner

end Fault.Slope

/- Moving the test endpoint alters only boundary loads in these two sectors. -/
namespace Fault.Slope

def ratio (A B : Array2) : Array2 := fun i j => A i j / B i j

structure Diagram (w h : ℕ) (H V K : Array2) : Prop extends Domain w h H V where
  sourceV : Source w h V 0 0
  sourceK : Source w h K 1 0
  zeroK : ∀ i, i ≤ w → K i (h + 1) = 0
  frame : Frame w h (ratio V H) (ratio K H)

variable {w h : ℕ} {H V K F : Array2} {r : ℕ → ℝ}

theorem Domain.val (p : Domain w h H V) (f : Array2)
    (i j) (a : i ≤ w) (b : j ≤ h) : H i j * ratio f H i j = f i j :=
  mul_div_cancel₀ _ (p.pos i j a b).ne'

theorem variant₁ (p : Diagram w h H V K)
    (src : Source w h F 1 0)
    (low : ∀ i, i ≤ w → V i (h + 1) * r i = F i (h + 1))
    (ord : ∀ i, i < w → r i < r (i + 1)) :
    Injects w h (ratio V H) (ratio F H) := by
  have a : Load w h (weights h H V) (ratio V H) one 0 0 := by
    simpa only [neg_zero] using p.load (r := one) p.sourceV (p.val V) (fun _ _ => mul_one _)
  have b := p.load (r := fun _ => 0) p.sourceK (p.val K)
    (fun i g => by rw [mul_zero, p.zeroK i g])
  have c := p.load src (p.val F) low
  have u := p.balanced a b (by norm_num) (.inl ⟨rfl, by norm_num⟩)
  have v := p.balanced a c (by norm_num) (.inl ⟨rfl, by norm_num⟩)
  exact transport u v p.frame.base p.frame.east (left_column u p.frame.east)
    (.inl (p.frame.down w · le_rfl ·)) (fun i g => ⟨le_rfl, ord _ g⟩)

theorem variant₂ (p : Diagram w h H V K)
    (src : Source w h F 0 1)
    (low : ∀ i, i ≤ w → V i (h + 1) * r i = F i (h + 1))
    (ord : ∀ i, i < w → r (i + 1) < r i)
    (pos : 0 < r w)
    (last : ∀ j, j < h → ratio F H w j < ratio F H w (j + 1)) :
    Injects w h (first (ratio V H) (ratio K H)) (fun i j => -ratio F H i j) := by
  let X := first (ratio V H) (ratio K H)
  let Y := second (ratio V H)
  let Z : Array2 := fun i j => -ratio F H i j
  have sx : Source w h (fun i j => H i j + V i j + K i j) 1 0 := by
    simpa using (p.source.add p.sourceV).add p.sourceK
  have a : Load w h (weights h H V) X one (-1) 0 := by
    have eq (i j) (e : i ≤ w) (g : j ≤ h) :
        H i j * X i j = H i j + V i j + K i j := by
      change H i j * (1 + ratio V H i j + ratio K H i j) = _
      rw [mul_add, mul_add, mul_one, p.val V _ _ e g, p.val K _ _ e g]
    simpa only [neg_zero] using p.load (r := one) sx eq
      (fun i e => by simp [one, p.zero i e, p.zeroK i e])
  have b : Load w h (weights h H V) Y (fun _ => -1) 0 0 := by
    have eq (i j) (e : i ≤ w) (g : j ≤ h) :
        H i j * Y i j = -(H i j + V i j) := by
      change H i j * -(1 + ratio V H i j) = _
      rw [mul_neg, mul_add, mul_one, p.val V _ _ e g]
    simpa using p.load (r := fun _ => -1) (p.source.add p.sourceV).neg eq
      (fun i e => by simp [p.zero i e])
  have c : Load w h (weights h H V) Z (fun i => -r i) 0 1 := by
    have eq (i j) (e : i ≤ w) (g : j ≤ h) : H i j * Z i j = -F i j := by
      change H i j * -ratio F H i j = _
      rw [mul_neg, p.val F _ _ e g]
    simpa using p.load (r := fun i => -r i) src.neg eq (fun i e => by rw [mul_neg, low i e])
  have bot (j) (e : j < h) : dy Y w j < 0 := by
    have k := p.frame.down w j le_rfl e
    simp only [Y, second, dy] at *
    linarith
  have fin (j) (e : j < h) : dy Z w j < 0 := sub_neg.mpr (neg_lt_neg (last j e))
  have u := p.balanced a b le_rfl (.inr ⟨by norm_num, rfl, bot 0 p.height⟩)
  have v := p.balanced a c zero_le_one (.inr ⟨by norm_num, rfl, fin 0 p.height⟩)
  exact transport u v p.frame.base' p.frame.east' (left_column u p.frame.east')
    (.inr ⟨by norm_num, neg_neg_of_pos pos, fun j e => ⟨bot j e, fin j e⟩⟩)
    (fun i e => ⟨le_rfl, neg_lt_neg (ord i e)⟩)

end Fault.Slope

/- Read finite Green functions using bounded ordinary coordinates. -/
namespace Fault.Grid

variable {m s i j : ℕ}

def ix (n k : ℕ) : Row n := ⟨min n k, by omega⟩

theorem ix_val (a : i ≤ m) : (ix m i).val = i := min_eq_right a
@[simp] theorem ix_zero (n) : ix n 0 = 0 := by ext; simp [ix]
@[simp] theorem ix_last (n) : ix n n = Fin.last n := by ext; simp [ix]
@[simp] theorem ix_fin (k : Row m) : ix m k.val = k := Fin.ext (ix_val (Nat.le_of_lt_succ k.isLt))

theorem ix_lt (a : i < j) (b : j ≤ m) : ix m i < ix m j := by
  rw [Fin.lt_def, ix_val b, ix_val (a.le.trans b)]
  exact a

theorem ix_prev (a : i ≤ m) : prev (ix m i) = ix m (i - 1) := by
  cases i with
  | zero => simp
  | succ i =>
    have eq : ix m (i + 1) = (⟨i, a⟩ : Fin m).succ := Fin.ext (ix_val a)
    rw [eq, prev_succ, Nat.add_sub_cancel]
    exact Fin.ext (ix_val (show i ≤ m by omega)).symm

theorem ix_next (a : i < m) : next (ix m i) = ix m (i + 1) := by
  unfold next
  rw [dif_pos (show (ix m i).val < m by rw [ix_val a.le]; exact a)]
  exact Fin.ext (by simp [ix_val a.le, ix_val (show i + 1 ≤ m from a)])

def sample (f : Field m s) : Slope.Array2 := fun i j => f (ix m i) (ix s j)

theorem sampled (f : Field m s) (a : i ≤ m) (b : j < s) :
    Slope.diffOp m (sample f) i j = rect false f (ix m i) (ix s j) := by
  have e : ix m i = 0 ↔ i = 0 := by rw [Fin.ext_iff, ix_val a]; rfl
  have l : ix m i = Fin.last m ↔ i = m := by rw [Fin.ext_iff, ix_val a]; rfl
  have up : f (ix m i) (ix s (j - 1)) = if j = 0 then f (ix m i) (ix s j)
      else f (ix m i) (ix s (j - 1)) := by split <;> simp_all
  have down : next (ix m i) = if i < m then ix m (i + 1) else ix m i := by
    split
    · exact ix_next (by assumption)
    · rw [show i = m by omega, ix_last, next_last]
  simp only [Slope.diffOp, sample, rect, line, ix_prev a, ix_prev b.le, down, ix_next b,
    true_and, Bool.false_eq_true, false_and, if_false, e, l]
  by_cases q : i = 0
  · subst i
    cases j with
    | zero => simp; split_ifs <;> first | ring1 | omega
    | succ j => simp; split_ifs <;> first | ring1 | omega
  · rw [if_neg q, if_neg q, ← up]
    split_ifs <;> first | ring1 | omega

end Fault.Grid

namespace Fault.Grid

variable {m k i j : ℕ} {g : Field m (m + 1)}

/-- The top half has k+1 rows above the axis at k+1, on n=2k+3. -/
structure Half (m k : ℕ) : Prop where
  order : m = 2 * k + 1
  tall : 0 < k

namespace Half

variable (p : Half m k)
include p

theorem under (a : j ≤ k) : ix (m + 1) j < (ix (m + 1) j).rev := by
  have h := p.order
  rw [Fin.lt_def, Fin.val_rev, ix_val (by omega : j ≤ m + 1)]
  omega

theorem axis : (ix (m + 1) (k + 1)).rev = ix (m + 1) (k + 1) := by
  have h := p.order
  rw [Fin.ext_iff, Fin.val_rev, ix_val (by omega : k + 1 ≤ m + 1)]
  omega

end Half

def horRatio (g : Field m (m + 1)) := Slope.ratio (sample (bottom g)) (sample (side g))
def diagRatio (g : Field m (m + 1)) := Slope.ratio (sample (flipX (side g))) (sample (side g))

theorem Green.quotient (hg : Green g) {l : Axis m} (hl : l < l.rev) (u : Row m) :
    0 < coord g u l := div_pos (hg.side_pos _ hl) (hg.bottom_pos ..)

theorem inverse_x (g : Field m (m + 1)) (i j) :
    horRatio g i j = 1 / coord g (ix m i) (ix (m + 1) j) := by
  rw [one_div, coord, inv_div]
  rfl

theorem Green.quotient₂ (hg : Green g) (p : Half m k) (i) (a : j ≤ k) :
    diagRatio g i j / horRatio g i j = coord g (ix m i).rev (ix (m + 1) j) := by
  simp only [diagRatio, horRatio, Slope.ratio, sample, flipX, coord, bottom_rev]
  rw [div_div_div_cancel_right₀ (hg.side_pos _ (p.under a)).ne']

theorem Green.frame (hg : Green g) (p : Half m k) :
    Slope.Frame m k (horRatio g) (diagRatio g) := by
  have h := p.order
  have positive (i j) (b : j ≤ k) : 0 < horRatio g i j ∧ 0 < diagRatio g i j :=
    ⟨div_pos (hg.bottom_pos ..) (hg.side_pos _ (p.under b)),
     div_pos (hg.side_pos _ (p.under b)) (hg.side_pos _ (p.under b))⟩
  refine ⟨fun i j _ => positive i j, ?_, ?_, ?_, ?_⟩
  · intro i j a b
    rw [Slope.dx, inverse_x, inverse_x, sub_pos]
    exact one_div_lt_one_div_of_lt (hg.quotient (p.under b) _)
      (hg.coord_x (ix_lt (Nat.lt_succ_self i) a) (p.under b))
  · intro i j _ b
    rw [Slope.dy, inverse_x, inverse_x, sub_pos]
    exact one_div_lt_one_div_of_lt (hg.quotient (p.under b) _)
      (hg.coord_y _ (ix_lt (Nat.lt_succ_self j) (by omega)) (p.under b))
  · intro i j a b
    apply (div_lt_div_iff₀ (positive i j b).1 (positive (i + 1) j b).1).mp
    rw [hg.quotient₂ p i b, hg.quotient₂ p _ b]
    exact hg.coord_x (Fin.rev_lt_rev.mpr (ix_lt (Nat.lt_succ_self i) a)) (p.under b)
  · intro i j _ b
    apply (div_lt_div_iff₀ (positive i (j + 1) b).1 (positive i j b.le).1).mp
    rw [hg.quotient₂ p i b, hg.quotient₂ p i b.le]
    exact hg.coord_y _ (ix_lt (Nat.lt_succ_self j) (by omega)) (p.under b)

end Fault.Grid

/- Sources of the four basic fields on the upper half. -/
namespace Fault.Grid

variable {m k i j : ℕ} {g : Field m (m + 1)}

def bottomPerturb (f : Field m (m + 1)) : Field m (m + 1) :=
  fun i j => side f i.rev j - strike f i j.rev
def near (f : Field m (m + 1)) : Field m (m + 1) :=
  fun i j => f i j - liftY f i j
def leftPerturb (f : Field m (m + 1)) : Field m (m + 1) :=
  fun i j => near f i j + f i.rev j.rev

theorem Green.near (hg : Green g) (u v) :
    rect false (Grid.near g) u v = mass 0 1 u v := by
  have e : rect false g = mass 0 0 := funext fun i => funext (hg i)
  unfold Grid.near
  rw [rect_sub, rect_lift, e, lift_source]
  simp only [A, E, Prod.swap, westPush]
  ring

theorem Green.side_lap (hg : Green g) (u v) :
    rect false (side g) u v = mass 0 0 u v - mass 0 0 u v.rev := by
  change rect false (fun i j => g i j - flipY g i j) u v = _
  rw [rect_sub, rect_flipY, hg, hg]

theorem Green.bottom_lap (hg : Green g) (u v) :
    rect false (bottom g) u v = mass 0 0 u v.rev + mass 0 0 u.rev v.rev := by
  change rect false (flipY (fun i j => g i j + flipX g i j)) u v = _
  rw [rect_flipY, rect_add, rect_flipX, hg, hg]

theorem Green.extra_lap (hg : Green g) (u v) (a : (0 : Axis m) ≠ v.rev) :
    rect false (bottomPerturb g) u v = mass 0 0 u.rev v := by
  have e : rect false g = mass 0 0 := funext fun i => funext (hg i)
  change rect false (fun i j => flipX (side g) i j - flipY (strike g) i j) u v = _
  rw [rect_sub, rect_flipX, rect_flipY, hg.side_lap, rect_strike, e]
  simp [strike, line, mass, a]

theorem Green.left_lap (hg : Green g) (u v) (a : (0 : Axis m) ≠ v.rev) :
    rect false (leftPerturb g) u v = mass 0 1 u v := by
  change rect false (fun i j => Grid.near g i j + flipY (flipX g) i j) u v = _
  rw [rect_add, rect_flipY, rect_flipX, hg, hg.near]
  simp [mass, a]

theorem no_zero_rev {l : Axis m} (a : l < l.rev) : (0 : Axis m) ≠ l.rev :=
  (lt_of_le_of_lt (Fin.zero_le l) a).ne

theorem reverse_eq (a : i ≤ m) : (0 : Row m) = (ix m i).rev ↔ i = m := by
  rw [Fin.ext_iff, Fin.val_zero, Fin.val_rev, ix_val a]
  omega

theorem index_eq (a : i ≤ m) : (0 : Row m) = ix m i ↔ i = 0 := by
  rw [Fin.ext_iff, Fin.val_zero, ix_val a, eq_comm]

theorem second_eq (a : j ≤ m + 1) : (1 : Axis m) = ix (m + 1) j ↔ j = 1 := by
  rw [Fin.ext_iff, ix_val a, eq_comm]
  rfl

theorem Half.roof (p : Half m k) (b : j ≤ k) : j < m + 1 := by
  have h := p.order
  omega

theorem Green.south_load (hg : Green g) (p : Half m k) :
    Slope.Source m k (sample (bottomPerturb g)) 1 0 := by
  intro i j a b _
  rw [sampled _ a (p.roof b), hg.extra_lap _ _ (no_zero_rev (p.under b))]
  simp [mass, reverse_eq a, index_eq (p.roof b).le, Slope.loadAt]

theorem Green.west_load (hg : Green g) (p : Half m k) :
    Slope.Source m k (sample (leftPerturb g)) 0 1 := by
  intro i j a b _
  rw [sampled _ a (p.roof b), hg.left_lap _ _ (no_zero_rev (p.under b))]
  simp only [mass, index_eq a, second_eq (p.roof b).le, Slope.loadAt]
  split_ifs <;> first | rfl | omega

theorem Green.diagram (hg : Green g) (p : Half m k) :
    Slope.Diagram m k (sample (side g)) (sample (bottom g)) (sample (flipX (side g))) := by
  have h := p.order
  have zero (i) : sample (side g) i (k + 1) = 0 := by simp [sample, side, p.axis]
  refine ⟨⟨by omega, p.tall, fun _ _ _ b => hg.side_pos _ (p.under b),
    fun _ _ => hg.bottom_pos .., fun i _ => zero i, ?_⟩, ?_, ?_, ?_, hg.frame p⟩
  · intro i j a b c
    rw [sampled _ a (p.roof b), hg.side_lap]
    have z : ¬(i = 0 ∧ j = 0) := by omega
    simp [mass, index_eq a, index_eq (p.roof b).le, no_zero_rev (p.under b), z, Slope.loadAt]
  · intro i j a b _
    rw [sampled _ a (p.roof b), hg.bottom_lap]
    simp [mass, no_zero_rev (p.under b), Slope.loadAt]
  · intro i j a b _
    rw [sampled _ a (p.roof b), rect_flipX, hg.side_lap]
    simp [mass, no_zero_rev (p.under b), reverse_eq a, index_eq (p.roof b).le, Slope.loadAt]
  · intro i _
    simp [sample, flipX, side, p.axis]

end Fault.Grid
