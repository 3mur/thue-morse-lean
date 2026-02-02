/- old code that shows why previous definitions were worse
or that I may want to borrow from later
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Stream.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic
import Mathlib.Data.Nat.Bits

def ThMoBad (n : Nat) : Bool :=
  if (n = 0) then
    false
  else if (Even n) then
    ThMoBad (n/2)
  else
    (ThMoBad (n-1)).not


def ThMo: List Bool -> Bool
| List.nil => false
| List.cons head tail => head ^^ ThMo tail


def ThMoEq  : ThMoBad = ThMo ∘ Nat.bits := by
  funext n
  induction n using Nat.binaryRec' with
  | z =>
    simp
    rw [ThMoBad,ThMo]
    simp
  | f b n z IH =>
    cases b
    . cases n
      . tauto
      nth_rw 1 [Nat.bit_val]
      simp
      rw [ThMoBad, ThMo]
      simp [IH]
    rw [ThMoBad]
    simp [Nat.even_iff]
    rw [Nat.bit_val, ThMoBad, ThMo]
    simp
    cases n
    simp [ThMo] at IH ⊢
    exact IH


def gThMo (ε : Stream' Bool) (n : Nat) : Bool :=
  if n = 0 then
    false
  else if Even n then
    (gThMo (ε.drop 1) (n / 2))
  else
    (gThMo ε (n - 1)) ^^ (ε 0)

def deltaThMo (δ : Nat) (n : Nat) : Bool :=
  (ThMoBad n) ^^ (ThMoBad (n+δ))


def deltagThMo (ε : Stream' Bool) (δ : Nat) (n : Nat) : Bool :=
  (gThMo ε n) ^^ (gThMo ε (n+δ))


@[simp]
theorem TM0isf : ThMoBad 0 = false := by
  rw [ThMoBad]
  simp only [↓reduceIte]

@[simp]
theorem evenDown (n : Nat) : ThMoBad (2*n) = ThMoBad n := by
  cases n
  . rw [mul_zero]
  rw [ThMoBad]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Nat.add_eq_zero, one_ne_zero, and_false, or_self,
    ↓reduceIte, even_two, Even.mul_right, ne_eq, not_false_eq_true, mul_div_cancel_left₀]

@[simp]
theorem oddDown (n : Nat) : ThMoBad (2*n + 1) = ! (ThMoBad n) := by
  rw [ThMoBad]
  simp only [Nat.add_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, one_ne_zero, and_false,
    ↓reduceIte, Nat.not_even_bit1, add_tsub_cancel_right, evenDown]

@[simp]
theorem TM1isT : ThMoBad 1 = true := by
  have odd := oddDown 0
  rw [mul_zero, zero_add, TM0isf, Bool.not_false] at odd
  exact odd

@[simp]
theorem TM2isT : ThMoBad 2 = true := by
  rw [← Nat.mul_one 2, evenDown, TM1isT]

@[simp]
theorem gTM0isF (ε : Stream' Bool) : gThMo ε 0 = false := by
  rw [gThMo]
  simp only [↓reduceIte]

theorem generalizedTrueisBasic : gThMo (fun _ => true) = ThMoBad := by
  funext
  rename ℕ => n
  induction n using Nat.strongRecOn with
  | ind n h =>
    rw [gThMo, ThMoBad]
    match n with
    | 0 => simp only [↓reduceIte]
    | n+1 =>
      unfold Stream'.drop Stream'.get
      cases em (Even (n+1)) with
      | inl e =>
        simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte, e]
        apply h
        apply Nat.bitwise_rec_lemma
        exact Nat.add_one_ne_zero n
      | inr o =>
        simp [o]
        rw [h n Nat.le.refl]

theorem deltaDilate2even (δ : Nat) (n : Nat) : deltaThMo δ n = deltaThMo (2*δ) (2*n) := by
  unfold deltaThMo
  cases n
  . simp only [TM0isf, zero_add, Bool.false_bne, mul_zero, evenDown]
  cases δ
  . simp only [add_zero, bne_self_eq_false, evenDown, mul_zero]
  simp only [evenDown, ← mul_add]

theorem deltaDilate2odd (δ : Nat)  (n : Nat) : deltaThMo δ n = deltaThMo (2*δ) (2*n + 1) := by
  unfold deltaThMo

  cases n
  . simp only [TM0isf, zero_add, Bool.false_bne, mul_zero, TM1isT, Bool.true_bne]
    rw [add_comm]
    simp only [oddDown, Bool.not_not]
  conv =>
    rhs
    rw [add_right_comm,← mul_add]
  simp only [oddDown,Bool.bne_not, Bool.not_bne, Bool.not_not]


theorem gOddDown (ε : Stream' Bool) (n: Nat) : gThMo ε (2*n + 1) = (gThMo ε (2*n)^^ ε 0) := by
  rw [gThMo]
  simp only [Nat.add_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, one_ne_zero, and_false,
    ↓reduceIte, Nat.not_even_bit1, add_tsub_cancel_right]

theorem gEvenDown (ε : Stream' Bool) (n: Nat) : gThMo ε (2*n) = gThMo (Stream'.drop 1 ε) n := by
  cases n
  . simp only [mul_zero, gTM0isF]
  rw [gThMo]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, Nat.add_eq_zero, one_ne_zero, and_false, or_self,
    ↓reduceIte, even_two, Even.mul_right, ne_eq, not_false_eq_true, mul_div_cancel_left₀]


theorem generalizedDoubleEvenDelta (ε : Stream' Bool) (δ : Nat) (n : Nat) :
 deltagThMo ε (2*δ) (2*n) = deltagThMo ε (2*δ) (2*n + 1) := by
  unfold deltagThMo
  conv =>
    rhs
    rw [gOddDown,add_right_comm,← mul_add,gOddDown,Bool.xor_right_comm]
    simp only [Bool.bne_self_right, Bool.bne_assoc, mul_add]

theorem generalizedEvenDeltaHalved (ε : Stream' Bool) (δ : Nat) (n : Nat) :
 deltagThMo (Stream'.drop 1 ε) δ n = deltagThMo ε (2*δ) (2*n) := by
  unfold deltagThMo
  conv =>
    rhs
    rw [gEvenDown]
    rw [← mul_add]
    rw [gEvenDown]

@[simp]
theorem modularthing (a b c : Nat) (h1 : c ≤ b+1) (h2 : 0 < c) : (a + (b-a%c)) % c = b % c := by
  rw [Nat.add_mod,Nat.add_mod_mod,Nat.add_sub_of_le]
  rw [Nat.le_iff_lt_add_one]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt a h2) h1


theorem move_into_mod {n m: ℕ}  (h2 : (n%m)+1 < m) : (n+1) % m=(n%m)+1 := by
  refine Nat.mod_eq_of_modEq ?_ h2
  refine Nat.ModEq.add_right 1 ?_
  exact Nat.ModEq.symm (Nat.mod_modEq n m)

theorem Nat.mod_add_cancel_right {a b c d : Nat} : (a % d = b % d) ↔ ((a + c) % d = (b + c) % d) :=
  ⟨fun H => add_mod_eq_add_mod_right c H,
  fun h => by
    cases d with
    | zero =>
      simp only [mod_zero, Nat.add_right_cancel_iff] at h ⊢
      exact h
    | succ d =>
      have pos := Nat.le_mul_of_pos_right c (zero_lt_succ d)
      have := Nat.add_mod_eq_add_mod_right (c*(d.succ)-c) h
      rw [Nat.add_assoc, Nat.add_sub_of_le pos, Nat.add_mul_mod_self_right,
          Nat.add_assoc, Nat.add_sub_of_le pos, Nat.add_mul_mod_self_right] at this
      exact this⟩

theorem doubleWithin4 (n : ℕ) : ∃ (o : ℕ), o<4 ∧ (ThMoBad (n+o) = ThMoBad (n+o+1)) := by
  refine Exists.intro ((5-n % 4)%4) ?b
  refine And.intro ?_ ?_
  .
    apply Nat.mod_lt
    simp only [gt_iff_lt, zero_lt_four]
  cases n
  . simp only [Nat.zero_mod, tsub_zero, Nat.reduceMod, zero_add, TM1isT, Nat.reduceAdd, TM2isT]
  rename ℕ=> n
  have a : ((n + 1 + (5 - (n + 1) % 4) % 4) % 4 = 1) := by
    simp only [Nat.add_mod_mod, Nat.reduceAdd, Nat.reduceLeDiff, Nat.ofNat_pos, modularthing,
      Nat.reduceMod]

  conv =>
    lhs
    rw [ThMoBad]
    simp
    arg 1
    rw [← Nat.not_odd_iff_even]
    rw [Nat.odd_iff]
    rw [Nat.odd_of_mod_four_eq_one a]
  simp only [not_true_eq_false, ↓reduceIte] -- not moving the not
  cases n
  . simp only [zero_add, Nat.one_mod, Nat.add_one_sub_one, Nat.mod_self, add_zero, TM0isf,
    Bool.not_false, Nat.reduceAdd, TM2isT]
  rename ℕ => n
  conv =>
    lhs
    rw [ThMoBad]
  simp
  have oneltfour : (1<4) := by simp
  conv at a =>
    conv =>
      rhs
      rw [← Nat.mod_eq_of_lt (a:=1) (b:=4) oneltfour]
      rw [← zero_add 1]
    rw [add_right_comm,← Nat.mod_add_cancel_right]
    rhs
    simp

  conv =>
    lhs
    arg 1
    rw [Nat.even_iff]

  have b := Nat.dvd_of_mod_eq_zero a
  have foureq2mul2 : 4=2*2 := Nat.mul_two 2
  nth_rw 1 [foureq2mul2] at b
  have c := dvd_of_mul_right_dvd b
  conv =>
    lhs
    arg 1
    rw [← Nat.dvd_iff_mod_eq_zero]
  simp only [c, ↓reduceIte]

  have a2 : ((n + 1 + 1 + (5 - (n + 1 + 1) % 4) % 4 )%4=1) := by
    simp
  rw [← add_left_inj 1] at a2
  have lt4 : (n + 1 + 1 + (5 - (n + 1 + 1) % 4) % 4) % 4 + 1 < 4 := by
    rw [a2]
    simp
  rw [← move_into_mod lt4] at a2
  simp at a2
  conv =>
    rhs
    rw [ThMoBad]
    simp
    rhs
    arg 1
    rw [← Even.mod_even_iff (a:=4) (Nat.even_iff.mpr rfl)]
    simp [a2]
    rfl

  simp
  have a2LeftEven : Even (n + 1 + 1 + (5 - (n + 1 + 1) % 4) % 4 + 1) := by
    rw [← Even.mod_even_iff (a:=4) (Nat.even_iff.mpr rfl), a2]
    simp
  rw [← Nat.two_mul_div_two_of_even a2LeftEven] at a2
  nth_rw 3 [foureq2mul2] at a2
  rw [mul_comm] at a2
  rw [Nat.mul_mod_mul_right] at a2
  nth_rw 4 [← one_mul 2] at a2
  rw [Nat.mul_left_inj (Nat.ne_zero_of_lt zero_lt_two)] at a2
  have one_le_left := Nat.mod_le ((n + 1 + 1 + (5 - (n + 1 + 1) % 4) % 4 + 1) / 2) 2
  rw [a2, Nat.one_le_iff_ne_zero] at one_le_left

  conv =>
    rhs
    rhs
    rw [ThMoBad]
    conv =>
      arg 1
      simp [one_le_left]

    simp [a2]
    arg 1
    rw [← Nat.not_odd_iff_even, Nat.odd_iff]
    simp [a2]
  simp
  have left_eq_right : (n + 1 + 1 + (5 - (n + 1 + 1) % 4) % 4 + 1) / 2 - 1 = (n + 1 + (5 - (n + 1 + 1) % 4) % 4) / 2  := by
    nth_rw 3 [add_assoc]
    rw [one_add_one_eq_two]
    rw [add_right_comm]
    nth_rw 2 [add_right_comm]
    rw [add_right_comm]
    conv =>
      lhs
      lhs
      rw [Nat.add_div_right (H:=zero_lt_two)]
    simp
  rw [left_eq_right]
