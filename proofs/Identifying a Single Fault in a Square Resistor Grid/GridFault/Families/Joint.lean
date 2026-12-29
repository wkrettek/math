import GridFault.Families.Prime119297

/-!
# Recovery with arbitrarily many independent exponents

The multiplier conditions are multiplicative. In particular they hold for
arbitrary powers of 3 and 19. The joint extension adds 5 and 17.
-/

noncomputable section

/- Collect the two independent families. The same odd exponent has to
work for every prime power in u. It can be constructed multiplicatively. -/
namespace Fault.Lattice.Prime119297

def rest := (119297^4 - 1) / 3

theorem rest_prop : rest * 3 = 119297^4 - 1 := by decide

def Ready (b u : ℕ) :=
  Odd u ∧ u.Coprime rest ∧ u.Coprime b ∧
    ∃ d : ℕ, Odd d ∧ d.Coprime b ∧ u ∣ 119297^d + 1

variable {b u v : ℕ}

theorem Ready.mul (x : Ready b u) (y : Ready b v) : Ready b (u * v) := by
  obtain ⟨a, c, k, d, hd, w, h⟩ := x
  obtain ⟨e, f, l, i, hi, z, r⟩ := y
  have t : u.lcm v ∣ 119297^(d * i) + 1 := Nat.lcm_dvd (Prime19457.extend h hi)
    (by rw [mul_comm d i]; exact Prime19457.extend r hd)
  have g : u.lcm v ∣ u * v := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  have o : Odd (u.lcm v) := (a.mul e).of_dvd_nat g
  have j : u * v ∣ (u.lcm v)^2 := by
    rw [sq]; exact mul_dvd_mul (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
  have m := Nat.coprime_mul_iff_left.mpr ⟨k, l⟩
  have n := Nat.Coprime.of_dvd_left g m
  exact ⟨a.mul e, Nat.coprime_mul_iff_left.mpr ⟨c, f⟩, m, _, (hd.mul hi).mul o.pow,
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨w, z⟩, n.pow_left 2⟩,
    lift_reflection o t j⟩

theorem Ready.of_factors (hu : 0 < u) (h : ∀ q, q.Prime → q ∣ u → Ready b q) : Ready b u := by
  induction u using Nat.recOnMul with
  | h0 => omega
  | h1 => exact ⟨by decide, by simp, by simp, 1, by decide, by simp, one_dvd _⟩
  | hp q hq => exact h _ hq (dvd_refl _)
  | h a c x y =>
    have t := Nat.pos_of_mul_pos_left hu
    have s := Nat.pos_of_mul_pos_right hu
    exact (x s fun r v f => h _ v (dvd_mul_of_dvd_left f _)).mul
      (y t fun r v f => h _ v (dvd_mul_of_dvd_right f _))

theorem Ready.gate (h : Ready b u) : Gate 128 119297 u := by
  obtain ⟨a, c, _, d, o, _, r⟩ := h
  apply Reflection.descend Prime119297.gate a _ _ r
  · apply (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _) c).dvd_of_dvd_mul_left
    rw [rest_prop]
    exact Nat.gcd_dvd_right _ _
  · intro e
    have w : 119297 ∣ 119297^d := dvd_pow_self _ o.pos.ne'
    exact (by decide : ¬119297 ∣ 1) ((Nat.dvd_add_right w).mp (e.trans r))
  exact (Nat.coprime_two_right.mpr a).pow_right 8

theorem Ready.adjoin (h : Ready b u) (l : b = 5 ∨ b = 17) (k : ℕ) :
    Gate 128 119297 (u * b^k) := by
  have g := h.gate
  obtain ⟨_, c, _, d, o, z, r⟩ := h
  rcases l with rfl|rfl
  · have no := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp z.symm
    simpa using Uniform.powers g r o c k 0 (.inr no) (.inl (by decide))
  have no := (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mp z.symm
  simpa using Uniform.powers g r o c 0 k (.inl (by decide)) (.inr no)

end Fault.Lattice.Prime119297

/- The two adjoining rules can use the same unbounded supply of primes. -/
namespace Fault.Lattice.Prime119297

def core : List ℕ := [3, 7, 19, 23, 47, 79, 167, 197, 199]
def extra : List ℕ := [11, 71, 131, 151, 191]

theorem covers {q b : ℕ} (l : b = 5 ∨ b = 17)
    (r : q ∈ core ∨ b = 17 ∧ q ∈ extra) : Ready b q := by
  rcases l with rfl|rfl
  · simp only [show ¬(5 : ℕ) = 17 by decide, false_and, or_false, core, List.mem_cons, List.not_mem_nil, or_false] at r
    rcases r with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide, by decide, by decide, 1, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 9, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 11, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 23, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 39, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 83, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 49, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 11, by decide, by decide, by decide⟩
  · simp only [true_and, extra, core, show (17 : ℕ) = 17 ↔ True by simp, List.mem_cons, List.not_mem_nil, or_false] at r
    rcases r with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl)
    · exact ⟨by decide, by decide, by decide, 1, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 3, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 9, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 11, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 23, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 39, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 83, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 49, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 11, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 5, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 35, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 65, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 75, by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide, 95, by decide, by decide, by decide⟩

theorem fresh (B : ℕ) :
    ∃ q, B < q ∧ q.Prime ∧ ∀ b : ℕ, b = 5 ∨ b = 17 → Ready b q := by
  obtain ⟨k, hk, kq⟩ := Nat.exists_infinite_primes (B + rest + 20)
  have ho := kq.odd_of_ne_two (by omega)
  obtain ⟨q, hq, h, r⟩ := Prime19457.large_factor 119297 kq ho (by decide)
  have rp : 0 < rest := by decide
  refine ⟨q, by omega, hq, fun b e => ?_⟩
  have bp : 0 < b := by omega
  exact ⟨hq.odd_of_ne_two (by omega),
    hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt rp (by omega)),
    hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bp (by omega)), k, ho,
    kq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bp (by omega)), r⟩

theorem joint_supply (B : ℕ) : ∃ q : ℕ → ℕ, StrictMono q ∧
    ∀ i, B < q i ∧ (q i).Prime ∧ ∀ b : ℕ, b = 5 ∨ b = 17 → Ready b (q i) := by
  have h := fun b => fresh b
  choose f hf using h
  let q : ℕ → ℕ := Nat.rec (f B) (fun _ r => f r)
  have s : StrictMono q := strictMono_nat_of_lt_succ (fun i => (hf (q i)).1)
  refine ⟨q, s, fun i => ⟨lt_of_lt_of_le (hf B).1 (s.monotone (Nat.zero_le i)), ?_⟩⟩
  cases i with
  | zero => exact (hf B).2
  | succ i => exact (hf (q i)).2

end Fault.Lattice.Prime119297

/- Full recovery for both enlarged sets, using the original corner readings. -/
namespace Fault.Grid
open Lattice

variable {m : ℕ}

/-- Arbitrary powers and products. The same f works for both choices of b. -/
theorem grid128_range (B : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, B < f i ∧ (f i).Prime) ∧
      ∀ b k u m : ℕ, (b = 5 ∨ b = 17) → m + 2 = 128 * (u * b^k) →
        (∀ q : ℕ, q.Prime → q ∣ u → q ∈ Prime119297.core ∨ (b = 17 ∧ q ∈ Prime119297.extra) ∨
          ∃ i, q = f i) → Claim m := by
  obtain ⟨f, s, h⟩ := Prime119297.joint_supply B
  refine ⟨f, s, fun i => ⟨(h i).1, (h i).2.1⟩, ?_⟩
  intro b k u m l n r
  have hu : 0 < u := by by_contra! v; rw [show u = 0 by omega, zero_mul, mul_zero] at n; omega
  apply grid128_prime119297 n
  refine (Prime119297.Ready.of_factors hu ?_).adjoin l _
  intro q p d
  rcases r q p d with a|a|⟨i, rfl⟩
  · exact Prime119297.covers l (.inl a)
  · exact Prime119297.covers l (.inr a)
  exact (h i).2.2 _ l

end Fault.Grid

/- The same sequence works simultaneously. A gcd combines the two
reflection exponents without importing either unwanted prime. -/
namespace Fault.Lattice.Joint
open Prime119297
variable {u : ℕ}

theorem reflection {d : ℕ} (o : Odd d) :
    u ∣ 119297^d + 1 ↔ (-(119297 : ZMod u))^d = 1 := by
  rw [← CharP.cast_eq_zero_iff (ZMod u) u _, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    o.neg_pow, neg_eq_iff_add_eq_zero]
  norm_num [add_comm]

theorem together (x : Ready 5 u) (y : Ready 17 u) (j k : ℕ) :
    Gate 128 119297 (u * 5^j * 17^k) := by
  have g := x.gate
  obtain ⟨_, m, _, d, h, l, e⟩ := x
  obtain ⟨_, _, _, f, r, w, z⟩ := y
  have c := Nat.gcd_dvd_left d f
  have o := h.of_dvd_nat c
  have t := (reflection o).mpr (pow_gcd_eq_one _ ((reflection h).mp e) ((reflection r).mp z))
  exact Uniform.powers g t o m j k
    (.inr ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left c l).symm))
    (.inr ((by decide : Nat.Prime 17).coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right d f) w).symm))

end Fault.Lattice.Joint

namespace Fault.Grid
open Lattice

theorem grid128_joint (B : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, B < f i ∧ (f i).Prime) ∧
      ∀ j k u m : ℕ, m + 2 = 128 * (u * 5^j * 17^k) →
        (∀ q : ℕ, q.Prime → q ∣ u → q ∈ Prime119297.core ∨ ∃ i, q = f i) → Claim m := by
  obtain ⟨f, s, h⟩ := Prime119297.joint_supply B
  refine ⟨f, s, fun i => ⟨(h i).1, (h i).2.1⟩, ?_⟩
  intro j k u m n r
  have hu : 0 < u := by by_contra! v; rw [show u = 0 by omega, zero_mul, zero_mul, mul_zero] at n; omega
  have x (b : ℕ) (l : b = 5 ∨ b = 17) : Prime119297.Ready b u := by
    apply Prime119297.Ready.of_factors hu
    intro q p d
    rcases r q p d with a|⟨i, rfl⟩
    · exact Prime119297.covers l (.inl a)
    exact (h i).2.2 _ l
  exact grid128_prime119297 n (Joint.together (x 5 (.inl rfl)) (x 17 (.inr rfl)) j k)

end Fault.Grid

/- A direct statement with four free exponents, and the additional
single factor of 5 for the longer list. -/
namespace Fault.Lattice.Joint
open Prime119297
variable {u : ℕ}

theorem first (h : Ready 17 u) (k : ℕ) : Gate 128 119297 (u * 5 * 17^k) := by
  have g := h.gate
  obtain ⟨_, c, _, d, o, z, t⟩ := h
  have no := (by decide : Nat.Prime 17).coprime_iff_not_dvd.mp z.symm
  simpa using Uniform.powers g t o c 1 k (.inl (by decide)) (.inr no)

end Fault.Lattice.Joint

namespace Fault.Grid
open Lattice

theorem grid128_joint_direct {m : ℕ} (a b c d : ℕ)
    (n : m + 2 = 128 * 3^a * 5^b * 17^c * 19^d) : Claim m := by
  obtain ⟨_, _, _, h⟩ := grid128_joint 0
  apply h b c (3^a * 19^d) m (by rw [n]; ring)
  intro q p z
  left
  rcases p.dvd_mul.mp z with t|t
  · have e := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (p.dvd_of_dvd_pow t)
    rw [e.resolve_left p.ne_one]
    decide
  have e := (Nat.dvd_prime (by decide : Nat.Prime 19)).mp (p.dvd_of_dvd_pow t)
  rw [e.resolve_left p.ne_one]
  decide

theorem grid128_extra_five (B : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, B < f i ∧ (f i).Prime) ∧
      ∀ k u m : ℕ, m + 2 = 128 * (u * 5 * 17^k) →
        (∀ q : ℕ, q.Prime → q ∣ u → q ∈ Prime119297.core ∨ q ∈ Prime119297.extra ∨ ∃ i, q = f i) → Claim m := by
  obtain ⟨f, s, h⟩ := Prime119297.joint_supply B
  refine ⟨f, s, fun i => ⟨(h i).1, (h i).2.1⟩, ?_⟩
  intro k u m n r
  have hu : 0 < u := by by_contra! v; rw [show u = 0 by omega, zero_mul, zero_mul, mul_zero] at n; omega
  apply grid128_prime119297 n
  refine Joint.first (Prime119297.Ready.of_factors hu ?_) k
  intro q p t
  rcases r q p t with a|a|⟨i, rfl⟩
  · exact Prime119297.covers (.inr rfl) (.inl a)
  · exact Prime119297.covers (.inr rfl) (.inr ⟨rfl, a⟩)
  exact (h i).2.2 _ (.inr rfl)

variable {m : ℕ}

theorem grid128_together (a b : ℕ) (n : m + 2 = 128 * (3^a * 19^b)) : Claim m :=
  grid128_joint_direct a 0 0 b (by rw [n]; ring)

theorem grid128_beyond (a b : ℕ) (n : m + 2 = 128 * (3^(a + 1) * 19^(b + 1))) :
    Claim m ∧ ¬(Gate 128 257 (3^(a + 1) * 19^(b + 1)) ∨ Gate 128 19457 (3^(a + 1) * 19^(b + 1))) :=
  ⟨grid128_together _ _ n, joint_failure
    (mul_dvd_mul (dvd_pow_self 3 (by omega)) (dvd_pow_self 19 (by omega)))⟩

end Fault.Grid
