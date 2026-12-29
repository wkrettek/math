import GridFault.Arithmetic.Polynomial

/-!
# Factorization and repeated squaring modulo 257
-/

noncomputable section

/- Transfer a factorization certificate checked over integers to an arbitrary field of characteristic 257. -/
namespace Fault.Lattice.Mask
open Arithmetic Arithmetic.Q2 Deep Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

theorem ev_map (f : R →+* S) (z : R) (a : Vec) :
    f (ev z a) = ev (f z) a := by
  induction a with
  | nil => simp [ev]
  | cons x u ih => rw [ev, ev, map_add, map_mul, map_intCast, ih]

theorem ev_pad (z : R) (a : Vec) : ev z (a++[0]) = ev z a := by
  induction a with
  | nil => simp [ev]
  | cons x u ih => rw [List.cons_append, ev, ev, ih]

variable {K : Type} [Field K] [CharP K 257]

theorem ev_mod (z : K) (a : Vec) : ev z (modP a) = ev z a := by
  induction a with
  | nil => rfl
  | cons x u ih =>
    change ev z (x % 257::modP u) = _
    have e : ((x % 257 : ℤ) : K) = (x : K) := by
      rw [Int.emod_def, Int.cast_sub, Int.cast_mul]
      have t : (257 : K) = 0 := by simpa using CharP.cast_eq_zero K 257
      rw [Int.cast_ofNat, t, zero_mul, sub_zero]
    rw [ev, ev, e, ih]

theorem factor [Fact (Nat.Prime 257)] {k : Vec} {a : List Vec}
    (h : carry = k.map (257*·)) (u : modP k = modP (lift2 (product a)++[0]))
    {z : K} (q : substZ z (digit 257) = 0) :
    ev ((z - 2)^2) (product a) = 0 := by
  have r : ev (X : ℤ[X]) k = substZ (2 + X : ℤ[X]) (digit 257) := by
    have c := ev_carry (X : ℤ[X])
    rw [h, ev_scale, Int.cast_ofNat] at c
    exact mul_left_cancel₀ (by norm_num : (257 : ℤ[X]) ≠ 0) c
  have d := congrArg (substZ (z - 2)) r
  rw [ev_map, sX, subst_map, map_add, map_ofNat, sX, add_sub_cancel, q] at d
  rw [← ev_mod, u, ev_mod, ev_pad, ev_lift] at d
  exact d

omit [CharP K 257] in
theorem piece {a : List Vec} {z : K} (h : ev z (product a) = 0) :
    ∃ l ∈ a, ev z l = 0 := by
  induction a with
  | nil => simp [product, ev] at h
  | cons c r ih =>
    rw [product, ev_mul] at h
    rcases mul_eq_zero.mp h with h|h
    · exact ⟨c, List.mem_cons_self, h⟩
    obtain ⟨l, t, s⟩ := ih h
    exact ⟨l, List.mem_cons_of_mem _ t, s⟩

end Fault.Lattice.Mask

/- Integer carry certificate for p=257. The seven residual factors need no irreducibility proof. -/
namespace Fault.Lattice.Mask

set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

def quotient : Vec := carry.map (·/257)
def power65 : Vec := List.replicate 65 0 ++ [1]
def f0 : Vec := [99, 1]
def f1 : Vec := [70, 155, 1]
def f2 : Vec := [134, 45, 0, 1]
def f3 : Vec := [10, 232, 201, 1]
def f4 : Vec := [86, 198, 170, 176, 1]
def f5 : Vec := [145, 109, 133, 173, 79, 32, 129, 45, 130, 88, 156, 74, 219, 234, 218, 122, 2, 38, 21, 215, 252, 99, 1]
def f6 : Vec := [226, 184, 254, 164, 59, 100, 238, 222, 34, 142, 54, 151, 177, 211, 28,
    79, 154, 210, 68, 255, 222, 33, 102, 202, 155, 219, 1]

def factors : List Vec := [[4], power65, [84, 1], [84, 1], f0, f1, f2, f3, f4, f5, f6]

end Fault.Lattice.Mask

/- Each binary step checks an ordinary polynomial identity modulo 257. The quotients and remainders
are untrusted. -/
namespace Fault.Lattice.Mask
open Arithmetic

abbrev Row := Bool × Vec × Vec
abbrev State := ℕ × Vec

def square (x : Vec) (b : Bool) := if b then 0::mul x x else mul x x
def shift (e : ℕ) (b : Bool) := if b then 2 * e + 1 else 2 * e

def run (f : Vec) (target : State) : State → List Row → Bool
| a, [] => a == target
| a, (b, q, r)::l =>
    (modP (square a.2 b) == modP (add (mul f q) r)) && run f target (shift a.1 b, r) l

variable {K : Type} [Field K] [CharP K 257] {f : Vec} {s t : State} {l : List Row} {z : K}

theorem accept (hz : ev z f = 0) (h : run f t s l = true) (e : ev z s.2 = z^s.1) :
    ev z t.2 = z^t.1 := by
  induction l generalizing s with
  | nil =>
    rw [run, beq_iff_eq] at h
    rwa [← h]
  | cons c l ih =>
    obtain ⟨b, q, r⟩ := c
    rw [run, Bool.and_eq_true, beq_iff_eq] at h
    apply ih h.2
    have w := congrArg (ev z) h.1
    rw [ev_mod, ev_mod, ev_add, ev_mul, hz, zero_mul, zero_add] at w
    change ev z r = z^(shift s.1 b)
    rw [← w]
    cases b <;> simp only [square, shift, Bool.false_eq_true, if_false, if_true, ev,
      Int.cast_zero, zero_add, ev_mul, e, pow_succ, pow_mul', sq]
    all_goals ring

def Check (f : Vec) (s t : State) := ∀ {K : Type} [Field K] [CharP K 257] (z : K),
    ev z f = 0 → ev z s.2 = z^s.1 → ev z t.2 = z^t.1

theorem cert {l : List Row} (h : run f t s l = true) : Check f s t :=
  fun _ e => accept e h

theorem Check.join {u : State} (h : Check f s t) (g : Check f t u) : Check f s u :=
  fun z e w => g z e (h z e w)

theorem initial {c : ℤ} {d e : ℕ}
    (h : Check f (0, 1::List.replicate d 0) (e, c::List.replicate d 0))
    (a : ev z f = 0) : z^e = (c : K) := by
  have v : ev z (List.replicate d 0) = 0 := by
    clear h
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [List.replicate_succ, ev]
      simp_all only [Int.cast_zero, mul_zero, add_zero]
  have q := h z a (by simp [ev, v])
  simpa [ev, v] using q.symm

end Fault.Lattice.Mask
