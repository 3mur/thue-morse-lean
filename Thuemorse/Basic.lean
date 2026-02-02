import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Stream.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Logic.Function.Iterate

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

def ThMoMutualRec (n : Nat) (u v : List Bool) : (List Bool) × (List Bool) :=
  match n with
  | 0 => (u , v)
  | n + 1 => ThMoMutualRec n (u ++ v) (v++u)

#eval ThMoMutualRec 4 [false] [true]

def ThMoFold (n: List Bool) : Bool :=
  List.foldr Bool.xor false n

def ThMoMorphism: FreeMonoid Bool →* FreeMonoid Bool :=
  FreeMonoid.lift (fun b =>(FreeMonoid.of b)*(FreeMonoid.of !b))

-- class isFreeMorphismLimit (f: FreeMonoid α → FreeMonoid α) (l: ℕ -> α) (a:α)  : Prop where
--   is_limit : ∀(c:ℕ), ∃(N:ℕ),∀(n:ℕ), (n>N → ∃h, (l c)=(f^[n] (FreeMonoid.of a)).toList[c]'h)

#eval ThMoFold (1134:ℕ ).bits == ThMo (1134:ℕ).bits

def gThMo (ε : Stream' Bool) (n : List Bool) : Bool :=
  match n with
  | List.nil => false
  | List.cons head tail => (head && ε.head) ^^ gThMo (ε.tail) tail

def deltaThMo (δ : Nat) (n : Nat) : Bool :=
  ThMo (n.bits) ^^ ThMo ((n+δ).bits)

def deltagThMo (ε : Stream' Bool) (δ : Nat) (n : Nat) : Bool :=
  (gThMo ε n.bits) ^^ (gThMo ε (n+δ).bits)

---------------------------------- END OF DEFS -------------------------------------

theorem ThMoMorphismDoublesLength (b : FreeMonoid Bool) : (ThMoMorphism b).toList.length = 2*b.toList.length := by
  induction b using FreeMonoid.recOn with
  | h0 => simp
  | ih x b h =>
    simp
    rw [h]
    rw [ThMoMorphism]--,FreeMonoid.lift_eval_of,FreeMonoid.toList_mul,FreeMonoid.toList_of,FreeMonoid.toList_of]
    simp
    ring

theorem ThMoMorphismLength (n : ℕ) : (ThMoMorphism^[n] (FreeMonoid.of false)).toList.length = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_comm,Function.iterate_add,Function.iterate_one,Function.comp,ThMoMorphismDoublesLength,ih]
    ring


theorem thMoMorphismIsThMo (n c : ℕ) (h): (ThMoMorphism^[c] (FreeMonoid.of false)).toList[n]'h = ThMo n.bits := by
  revert n
  induction c with
  | zero =>
    simp [ThMo]
  | succ c ih =>
    intro n
    induction n using Nat.binaryRec with
    | z =>
      intro h
      -- simp only [Function.iterate_succ, Function.comp_apply]
      rw [ThMoMorphismLength] at h
      let x := Nat.two_pow_pos c
      rw [← ThMoMorphismLength] at x

      let h2:= (ih 0 x)
      
      sorry
    | f b n h =>
      sorry


-- instance thMoMorphismLimit : isFreeMorphismLimit (ThMoMorphism) (fun n => ThMo n.bits) (false) where
--   is_limit := by
--     intro c
--     apply Exists.intro c.bits.length
--     intro n
--     intro ngt
--     induction n with
--     | zero =>
--       exfalso
--       revert ngt
--       exact fun ngt => Nat.not_succ_le_zero c.bits.length ngt
--     | succ n a
--     sorry




theorem thMoFold_eq_ThMo : ThMoFold = ThMo := by
  apply funext
  intro x
  induction x with
  | nil => rw [ThMo,ThMoFold,List.foldr]
  | cons head tail ih =>
   rw [ThMoFold,List.foldr,ThMo,Bool.xor_right_inj,← ThMoFold,ih]



def ThMo3: Nat-> Bool
  | 0 => false
  | Nat.succ n => (n.succ).testBit 0 ^^ (ThMo3 (n.succ >>> 1))



#eval (ThMo (Nat.bits 0b11110011)) = ThMo3 0b11110011

@[simp]
theorem modularthing (a b c : Nat) (h1 : c ≤ b+1) (h2 : 0 < c) : (a + (b-a%c)) % c = b % c := by
  rw [Nat.add_mod,Nat.add_mod_mod,Nat.add_sub_of_le]
  rw [Nat.le_iff_lt_add_one]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt a h2) h1

-- unnecessary rn, but still a nice thm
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


theorem move_into_mod {n m: ℕ}  (h2 : (n%m)+1 < m) : (n+1) % m=(n%m)+1 := by
  refine Nat.mod_eq_of_modEq ?_ h2
  refine Nat.ModEq.add_right 1 ?_
  exact Nat.ModEq.symm (Nat.mod_modEq n m)


theorem one_mod_four_bits {n:ℕ} (h: n%4 = 1) : ( n = Nat.bit true (Nat.bit false (n/4)) ∧ n+1= Nat.bit false (Nat.bit true (n/4))) := by
  simp [Nat.bit_val]
  ring_nf
  have two_eq_one_add_one : (2:Nat)=(1+1) := by rfl
  simp only [two_eq_one_add_one,Nat.add_assoc,Nat.add_right_inj,and_self]
  rw [mul_comm, Nat.mul_div_self_eq_mod_sub_self,h, Nat.add_sub_cancel']
  rw [← h]
  exact Nat.mod_le n 4


theorem bitDown {b:Bool} {n:ℕ} : ThMo (Nat.bit b n).bits = (b ^^ ThMo n.bits) := by
  -- cases n <;> cases b <;> simp [ThMo, Nat.bit]
  cases n
  . cases b
    . simp [Nat.bit]
    . simp [ThMo]
  . simp [Nat.bits_append_bit, ThMo]

theorem double_within_4 (n :ℕ) : ∃ (o : ℕ), o<4 ∧ (n+o)%2=1 ∧  (ThMo (n+o).bits = ThMo (n+o+1).bits) := by
  refine Exists.intro ((5-n % 4)%4) ?b
  apply And.intro
  . refine Nat.mod_lt ?_ (Nat.zero_lt_succ 3)
  have a : (n + (5 - n % 4) % 4) % 4 = 1 := by
    simp [modularthing]
  apply And.intro
  exact Nat.odd_of_mod_four_eq_one a
  cases' one_mod_four_bits a with b c
  nth_rw 1 [b,c]
  repeat rw [bitDown]
  apply Bool.xor_left_comm

theorem even_then_opposite {n:ℕ} (h:n%2=0) : (ThMo n.bits) ≠ ThMo (n+1).bits := by
  rw [← Nat.mod_add_div n 2, h, add_comm]
  nth_rw 2 [add_zero]
  rw [← Bool.toNat_false, ← Bool.toNat_true
    , ← Nat.bit_val false (n/2),← Nat.bit_val true (n/2)
    , bitDown,bitDown]
  simp


theorem doublething {a b c d : Bool} (h1:a=b) (h2:c≠d) : (a≠c) ∨ (b≠d):=by
  cases Classical.em (a=c) with
  |inl n =>
    rw [h1] at n
    rw [← n] at h2
    exact Or.inr h2
  |inr n =>
    exact Or.inl n


theorem non_overlap (length ini : Nat) (h1: length>0) :
  (∃ o : ℕ, o<=length ∧ (ThMo (ini+o).bits ≠ ThMo (ini+length+o).bits)) := by
  induction length using Nat.binaryRec generalizing ini with
  | z =>
    contradiction
  | f b len IH =>
    cases b
    . rcases (IH ini.div2 (Nat.pos_of_mul_pos_left h1)) with ⟨a, c⟩
      use Nat.bit false a
      conv => lhs; simp [Nat.bit]
      rwa [← Nat.bit_decomp ini
        , ← Nat.bit_add',← Nat.bit_add',← Nat.bit_add'
        , bitDown,bitDown
        , ne_eq,Bool.xor_right_inj]
    . match len with
      | 0 =>
        cases Classical.em (Even ini) with
        | inl ev =>
          use 0
          simp
          rw [Nat.even_iff] at ev
          exact even_then_opposite ev
        | inr o =>
          use 1
          simp [Nat.bit]
          rw [← Nat.even_add_one,Nat.even_iff] at o
          exact even_then_opposite o
      | 1 =>
        rcases (double_within_4 ini) with ⟨o, olt4, odd, c⟩
        cases Classical.em (o<3) with
        | inl olt3 =>
          have pair2even : (ini + (Nat.bit true 1) + o)%2 = 0 := by
            simp [add_right_comm,Nat.add_mod,odd,Nat.bit_mod_two]
          cases doublething c (even_then_opposite pair2even) with
          | inl h =>
            use o
            -- refine And.intro ?_ h
            simpa [Nat.bit, Nat.le_of_lt olt3] -- exchange a for line above?
          | inr h =>
            use o+1
            refine And.intro ?_ h
            simp [Nat.bit,cond_true,Nat.add_one_le_iff,olt3]
          -- cases Classical.em (ThMo (ini + o).bits = ThMo (ini + Nat.bit true (1) + o).bits) with
          -- | inr neq =>
          --   use o
          --   simpa [Nat.bit, Nat.le_of_lt olt3]
          -- | inl eq =>
          --   use (o+1)
          --   simp [Nat.bit, Nat.add_one_le_iff, olt3, ← add_assoc, ← c, eq]
          --   exact even_then_opposite pair2even
        | inr oge3 =>
          rw [Nat.eq_of_lt_succ_of_not_lt olt4 oge3] at odd c
          simp only [Nat.succ_mod_two_eq_one_iff,Nat.add_mod_right] at odd
          cases Classical.em (ThMo (ini).bits = ThMo (ini + 3).bits) with
          | inr neq =>
            use 0
            simp [Nat.bit, neq]
          | inl eq =>
            use 1
            simp [Nat.bit, ← eq, ← c]
            exact (even_then_opposite odd).symm
      | n+2 =>
        have gt4 :  4 < Nat.bit true (n+2) := Nat.lt_of_sub_eq_succ rfl
        rcases (double_within_4 ini) with ⟨o, olt4, odd, c⟩
        cases Classical.em (ThMo (ini + o).bits = ThMo (ini + Nat.bit true (n+2) + o).bits) with
        | inr neq =>
          use o
          simpa [Nat.le_of_lt (Nat.lt_trans olt4 gt4)]
        | inl eq =>
          use (o+1)
          simp only [Nat.add_one_le_iff, Nat.lt_trans olt4 gt4,true_and,
          ← add_assoc, ← c, eq]
          have pair2even : (ini + (Nat.bit true (n+2)) + o)%2 = 0 := by
            simp [add_right_comm,Nat.add_mod,odd,Nat.bit_mod_two]
          exact even_then_opposite pair2even


----------------------delta stuff------------------------------------------------
theorem delta_one_even (n:ℕ) : deltaThMo 1 (2*n)  = true := by
  rw [deltaThMo]
  nth_rw 1 [← add_zero (2*n)]
  rw [← Bool.toNat_false,← Bool.toNat_true,← Nat.bit_val,← Nat.bit_val,
    bitDown,bitDown,
    Bool.false_xor, Bool.xor_comm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false
    ]

theorem delta_one_odd (n:ℕ) : deltaThMo 1 (2*n+1) = !deltaThMo 1 n := by
  rw [deltaThMo,add_assoc,← mul_add_one,← add_zero (2*(n+1))]
  nth_rw 1 [← Bool.toNat_true,← Bool.toNat_false]
  rw [← Nat.bit_val,← Nat.bit_val,bitDown,bitDown,
    Bool.false_xor,Bool.xor_assoc,← deltaThMo,Bool.true_xor]

----------------------GENERALIZED STUFF----------------------------------------------

theorem generalized_bit_down {b:Bool} {n:ℕ} {ε: Stream' Bool} :
  gThMo ε (Nat.bit b n).bits = ((ε.head && b) ^^ gThMo ε.tail n.bits) := by
  cases n
  . cases b
    . simp [Nat.bit,gThMo]
    . simp [gThMo]
  . simp [Nat.bits_append_bit, gThMo, Bool.and_comm]

theorem generalized_true_is_normal : gThMo (fun _ => true)  = ThMo := by
  funext n
  induction n with
  | nil => rw [ThMo, gThMo]
  | cons head tail ih =>
    have tail_is_self : Stream'.tail (fun x => true) = (fun x => true) := by
      rfl
    rw [ThMo,gThMo,
    Stream'.head,Stream'.get,
    tail_is_self, Bool.and_true, ih]


theorem generalized_double_even_delta (ε : Stream' Bool) (δ : Nat) (n : Nat) :
  deltagThMo ε (Nat.bit false δ) (Nat.bit false n) = deltagThMo ε (Nat.bit false δ) (Nat.bit true n) := by
  unfold deltagThMo
  rw [← Nat.bit_add',← Nat.bit_add']
  repeat1' rw [generalized_bit_down]
  cases ε.head <;> simp

theorem generalized_even_delta_halved (ε : Stream' Bool) (δ : ℕ) (n : ℕ) :
  deltagThMo ε (Nat.bit false δ) (Nat.bit false n) = deltagThMo ε.tail δ n  := by
  rw [deltagThMo,← Nat.bit_add,
      generalized_bit_down,generalized_bit_down,
      ← Bool.xor_assoc,Bool.xor_right_comm (x:=ε.head && false),Bool.xor_self,Bool.false_xor,
      ← deltagThMo]

theorem generalized_even_dilate (ε : Stream' Bool) (δ n : ℕ) {b : Bool} : deltagThMo ε (Nat.bit false δ) (Nat.bit b n) = deltagThMo ε.tail δ n :=by
    rw [deltagThMo,← Nat.bit_add',
      generalized_bit_down,generalized_bit_down,
      ← Bool.xor_assoc,Bool.xor_right_comm (x:=ε.head && b),Bool.xor_self,Bool.false_xor,
      ← deltagThMo]



theorem even_delta_dilate (δ : Nat) (n:Nat) {b:Bool} : deltaThMo (Nat.bit false δ) (Nat.bit b n)=deltaThMo δ n := by
  unfold deltaThMo
  rw [← generalized_true_is_normal, ← deltagThMo,← deltagThMo]
  have tail_eq_self : (fun x=>true)=Stream'.tail (fun x=>true) := by rfl
  nth_rw 2 [tail_eq_self]
  exact generalized_even_dilate (fun x=>true) δ n


theorem gThMo0eq0 {ε : Stream' Bool} : gThMo ε (0:ℕ).bits = false := by
  rw [Nat.zero_bits, gThMo]

theorem gThMo1eqE0 {ε : Stream' Bool} : gThMo ε (1:ℕ).bits = ε.head := by
  rw [Nat.one_bits, gThMo,gThMo,Bool.true_and,Bool.xor_false]

theorem gThMoShift {ε : Stream' Bool} (s : ℕ) : gThMo ε (1 <<< s).bits = ε s := by
  revert ε
  induction s with
  | zero =>
    rw [Nat.shiftLeft_zero]
    exact gThMo1eqE0
  | succ s ih =>
    rw [Nat.shiftLeft_add]
    rw [Nat.shiftLeft_eq,Nat.pow_one,mul_comm,← Nat.add_zero (2*1 <<<s),← Bool.toNat_false,← Nat.bit_val]
    intro e
    rw [generalized_bit_down,Bool.and_false,Bool.false_xor]
    exact ih


theorem bit_add_bit {m n : ℕ} {b c : Bool} (h : b=false ∨ c = false) : Nat.bit b m + Nat.bit c n = Nat.bit (b || c) (m+n) := by
  cases h with
  | inl h =>
    rw [h]
    rw [Nat.bit_add,Bool.false_or]
  | inr h =>
    rw [h, Nat.bit_add',Bool.or_false]

theorem Bool.or_eq_xor_if {b c :Bool} (h : b=false ∨ c=false) : (b|| c)=(b^^c) := by
  cases h with
  | inl h => rw [h,Bool.false_xor,Bool.false_or]
  | inr h => rw [h,Bool.xor_false,Bool.or_false]

def binaryRecPair {motive : Nat → Nat → Sort u} (zl : ∀n, motive 0 n) (zr : ∀n, motive n 0)
(f : ∀ b c n m, motive n m → motive (Nat.bit b n) (Nat.bit c m)) (n m : Nat) : motive n m := by
  if n0 : n=0 then
    rw [n0]
    exact zl m
  else
    if m0 : m=0 then
      rw [m0]
      exact zr n
    else
      let x := f (n.testBit 0) (m.testBit 0) (n >>> 1) (m >>> 1) (binaryRecPair zl zr f (n >>> 1) (m >>> 1))
      rw [Nat.bit_testBit_zero_shiftRight_one,Nat.bit_testBit_zero_shiftRight_one] at x
      exact x

theorem gThMo_two_pow (n : Nat) (ε : Stream' Bool) : gThMo ε (2^n).bits = ε n := by
  revert ε
  induction n with
  | zero =>
    intro ε
    rw [pow_zero,gThMo1eqE0,Stream'.head,Stream'.get]
  | succ n ih =>
    intro ε
    rw [pow_add,pow_one,mul_comm,← add_zero (2*2^n),← Bool.toNat_false,← Nat.bit_val,
    generalized_bit_down,Bool.and_false,Bool.false_xor, ih,Stream'.tail,Stream'.get]

theorem gThMo_mul_two_pow (n s : Nat) (ε : Stream' Bool) : gThMo ε (n*2^s).bits = gThMo (ε.drop s) n.bits := by
  revert ε
  induction s with
  | zero =>
    intro ε
    rw [pow_zero,mul_one]
    rfl
  | succ s ih =>
    intro ε
    rw [Nat.pow_add_one',mul_left_comm,← add_zero (2*(n*2^s)),← Bool.toNat_false,← Nat.bit_val,
    generalized_bit_down, Bool.and_false,Bool.false_xor, ih]
    rfl

theorem gThMo_bitwise_and_split {ε: Stream' Bool} {m n :ℕ} (h:∀(i:ℕ), (m.testBit i && n.testBit i)=false)
: gThMo ε (m+n).bits= (gThMo ε m.bits ^^ gThMo ε n.bits) := by
  revert ε
  induction m ,n using binaryRecPair with
  | zl n=>
    intro ε
    rw [zero_add,gThMo0eq0,Bool.false_xor]
  | zr n =>
    intro ε
    rw [add_zero,gThMo0eq0,Bool.xor_false]
  | f b c n m ih=>
      intro ε
      have h2 := h 0
      rw [Nat.testBit_zero,Nat.testBit_zero] at h2
      rw [Nat.bit_mod_two,Nat.bit_mod_two] at h2
      simp only [Bool.toNat_eq_one, Bool.decide_eq_true] at h2
      rw [Bool.and_eq_false_eq_eq_false_or_eq_false] at h2
      rw [bit_add_bit h2]
      rw [generalized_bit_down,generalized_bit_down,generalized_bit_down]
      rw [Bool.xor_right_comm]
      rw [← Bool.xor_assoc]
      rw [← Bool.and_xor_distrib_left]
      rw [Bool.or_eq_xor_if h2]
      rw [Bool.xor_assoc,Bool.xor_right_inj]
      rw [← Nat.and_forall_add_one] at h
      let h := h.right
      conv at h =>
        rhs
        rw [Nat.testBit_add_one, Nat.testBit_add_one]
        rw [Nat.bit_div_two,Nat.bit_div_two]
      simp [h] at ih
      rw [Bool.xor_comm]
      exact ih



lemma no_shared_one_if_lt_two_pow {x r s: Nat} (h : x<2^s) : (∀i, ((r*2^s).testBit i && x.testBit i)=false) := by
  intro i
  cases Classical.em (i<s) with
  | inl h2 =>
    rw [Nat.testBit_mul_two_pow]
    simp [h2]
  | inr h2 =>
    rw [mul_comm]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_of_le Nat.one_lt_two (not_lt.mp h2))),
    Bool.and_false]



lemma has_cube_if_two_false (ε : Stream' Bool) (s :ℕ) (f : ε s = false) (f1 : ε (s+1)=false) : ∃ (n l : ℕ), ∀ o : ℕ , o < l+1 -> (gThMo ε (n+o).bits = gThMo ε (n+(l+1)+o).bits ∧ gThMo ε (n+o).bits = gThMo ε (n+(l+1)+(l+1)+o).bits) :=by
  apply Exists.intro 0
  apply Exists.intro (2^s -1)
  rw [Nat.sub_add_cancel (Nat.one_le_pow s 2 Nat.zero_lt_two)]
  intro o a
  rw [zero_add,zero_add,← two_mul]
  nth_rw 1 [← one_mul (2^s)]
  rw [gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a),gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a)]
  rw [one_mul,← Nat.pow_add_one',gThMo_two_pow,gThMo_two_pow,f,f1,Bool.false_xor,and_self]



-- could be has quad
theorem has_cube (ε : Stream' Bool) (s : ℕ) (f : ε s = false) : ∃ (n l : ℕ), ∀ o : ℕ , o < l+1 -> (gThMo ε (n+o).bits = gThMo ε (n+(l+1)+o).bits ∧ gThMo ε (n+o).bits = gThMo ε (n+(l+1)+(l+1)+o).bits) := by
  cases Classical.em (ε (s+1)=false) with
  | inl h =>
    exact has_cube_if_two_false ε s f h
  | inr h =>
    rw [Bool.not_eq_false] at h
    cases Classical.em (ε (s+2)) with
    | inl h2 =>
      apply Exists.intro (2^(s+1))
      apply Exists.intro (2^s -1)
      rw [Nat.sub_add_cancel (Nat.one_le_pow s 2 Nat.zero_lt_two)]
      intro o a
      rw [Nat.pow_add_one',← Nat.add_one_mul,← Nat.add_one_mul]
      rw [gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a),gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a),gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a)]
      rw [add_assoc,one_add_one_eq_two,← two_mul,mul_assoc]
      rw [add_mul]
      rw [← Nat.pow_add_one',one_mul,← one_mul (2^(s+1)),gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_add_one s))),one_mul]
      rw [← Nat.pow_add_one']
      rw [gThMo_two_pow,gThMo_two_pow,gThMo_two_pow,f,h,h2,Bool.xor_false,Bool.true_xor,and_self]
    | inr h2 =>
      rw [Bool.not_eq_true] at h2
      cases Classical.em (ε (s+3)) with
      | inl h3 =>
        apply Exists.intro ((2*2+2)*(2^s))
        apply Exists.intro (2^s -1)
        rw [Nat.sub_add_cancel (Nat.one_le_pow s 2 Nat.zero_lt_two)]
        intro o a
        rw [← Nat.add_one_mul (m:=2^s),← Nat.add_one_mul (m:=2^s),
          gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a), gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a), gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow a),
          add_assoc (b:=1) (c:=1), one_add_one_eq_two,add_assoc (2*2) 2 2, ← two_mul,← two_mul,← mul_assoc,
          add_mul,mul_assoc, ← Nat.pow_add_one', ← Nat.pow_add_one', ← one_mul (2^(s+1+1)), gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_add_one (s+1)))),one_mul,
          Nat.add_one_mul,← add_one_mul 2 2,mul_assoc,← Nat.pow_add_one',gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_add_one s))),
          add_one_mul, ← Nat.pow_add_one',← one_mul (2^(s+1+1)),gThMo_bitwise_and_split (no_shared_one_if_lt_two_pow (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_add_one (s+1)))),one_mul,
          mul_assoc,← Nat.pow_add_one',mul_assoc,← Nat.pow_add_one',← Nat.pow_add_one',
          gThMo_two_pow,gThMo_two_pow,gThMo_two_pow,gThMo_two_pow,f,h,h2,h3,Bool.false_xor,Bool.xor_false,Bool.true_xor, and_self]
      | inr h3 =>
        rw [Bool.not_eq_true] at h3
        exact has_cube_if_two_false ε (s+2) h2 h3
