import EthLib.Cryptography.Hash.Keccak

namespace Crypto.Keccak256

open EthLib.Cryptography.Hash.Keccak

/-- The two stack arrays hold 25 words each. The first, starting at word
zero, holds the Keccak state and the second holds the rho/pi result. -/
inductive Location where
  | stack (word : Nat)
  | register (index : Nat)
  deriving DecidableEq, Repr

inductive WordExpr where
  | initial (place : Location)
  | roundConstant
  | literal (word : UInt64)
  | add (a b : WordExpr)
  | xor (a b : WordExpr)
  | and (a b : WordExpr)
  | or (a b : WordExpr)
  | not (a : WordExpr)
  | left (a : WordExpr) (count : Nat)
  | right (a : WordExpr) (count : Nat)
  | rotate (a : WordExpr) (count : Nat)
  deriving DecidableEq, Repr

def WordExpr.eval (value : Location → UInt64) (rc : UInt64) : WordExpr → UInt64
  | .initial place => value place
  | .roundConstant => rc
  | .literal word => word
  | .add a b => a.eval value rc + b.eval value rc
  | .xor a b => a.eval value rc ^^^ b.eval value rc
  | .and a b => a.eval value rc &&& b.eval value rc
  | .or a b => a.eval value rc ||| b.eval value rc
  | .not a => ~~~a.eval value rc
  | .left a count => a.eval value rc <<< count.toUInt64
  | .right a count => a.eval value rc >>> count.toUInt64
  | .rotate a count => rotl (a.eval value rc) count.toUInt64

/-- Order the two operands of a commutative operation by their outer forms.
For the expressions in one round this reconciles the order of the operands
chosen by the assembly with the order in the EthLib definitions. -/
private def WordExpr.rank : WordExpr → Nat
  | .initial (.stack i) => i
  | .initial (.register i) => 50 + i
  | .roundConstant => 100
  | .literal _ => 101
  | .xor .. => 102
  | .and .. => 103
  | .or .. => 104
  | .not .. => 105
  | .left .. => 106
  | .right .. => 107
  | .rotate .. => 108
  | .add .. => 109

def WordExpr.mix (a b : WordExpr) : WordExpr :=
  if a.rank ≤ b.rank then .xor a b else .xor b a

def WordExpr.mask (a b : WordExpr) : WordExpr :=
  if a.rank ≤ b.rank then .and a b else .and b a

def WordExpr.rot (a : WordExpr) (count : Nat) : WordExpr :=
  if count = 0 then a else .rotate a count

def WordExpr.join (a b : WordExpr) : WordExpr :=
  match a, b with
  | .right x high, .left y low =>
    if x = y ∧ low + high = 64 then x.rot low else .or a b
  | _, _ => .or a b

private theorem rotate_zero (word : UInt64) : rotl word 0 = word := by
  have right : word >>> (64 : UInt64) = word := by
    apply UInt64.toBitVec_inj.mp
    change word.toBitVec >>> 0#64 = word.toBitVec
    simp
  simp [rotl, right]

@[simp] theorem WordExpr.eval_mix (values : Location → UInt64) (rc : UInt64) (a b : WordExpr) :
    (a.mix b).eval values rc = a.eval values rc ^^^ b.eval values rc := by
  unfold mix
  split <;> simp [eval, UInt64.xor_comm]

@[simp] theorem WordExpr.eval_mask (values : Location → UInt64) (rc : UInt64) (a b : WordExpr) :
    (a.mask b).eval values rc = a.eval values rc &&& b.eval values rc := by
  unfold mask
  split <;> simp [eval, UInt64.and_comm]

@[simp] theorem WordExpr.eval_rot (values : Location → UInt64) (rc : UInt64) (a : WordExpr)
    (count : Nat) :
    (a.rot count).eval values rc = rotl (a.eval values rc) count.toUInt64 := by
  by_cases z : count = 0
  · subst count
    simp [rot, rotate_zero]
  · simp [rot, z, eval]

@[simp] theorem WordExpr.eval_join (values : Location → UInt64) (rc : UInt64) (a b : WordExpr) :
    (a.join b).eval values rc = a.eval values rc ||| b.eval values rc := by
  cases a <;> cases b <;> try rfl
  case right.left a high b low =>
    simp only [join]
    by_cases same : a = b ∧ low + high = 64
    · rw [if_pos same]
      rcases same with ⟨rfl, sum⟩
      have count : (64 : UInt64) - low.toUInt64 = high.toUInt64 := by
        apply UInt64.toBitVec_inj.mp
        change 64#64 - BitVec.ofNat 64 low = BitVec.ofNat 64 high
        rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) 64 low (by omega) (by omega)]
        congr 1
        omega
      simp only [eval_rot, rotl, count, eval]
      exact UInt64.or_comm _ _
    · rw [if_neg same]
      rfl

inductive Term where
  | read (place : Location)
  | roundConstant
  | literal (word : UInt64)
  | add (a b : Term)
  | xor (a b : Term)
  | and (a b : Term)
  | or (a b : Term)
  | not (a : Term)
  | left (a : Term) (count : Nat)
  | right (a : Term) (count : Nat)
  | rotate (a : Term) (count : Nat)
  deriving Repr

def Term.eval (values : Location → UInt64) (rc : UInt64) : Term → UInt64
  | .read place => values place
  | .roundConstant => rc
  | .literal word => word
  | .add a b => a.eval values rc + b.eval values rc
  | .xor a b => a.eval values rc ^^^ b.eval values rc
  | .and a b => a.eval values rc &&& b.eval values rc
  | .or a b => a.eval values rc ||| b.eval values rc
  | .not a => ~~~a.eval values rc
  | .left a count => a.eval values rc <<< count.toUInt64
  | .right a count => a.eval values rc >>> count.toUInt64
  | .rotate a count => rotl (a.eval values rc) count.toUInt64

def Term.reads : Term → List Location
  | .read place => [place]
  | .roundConstant | .literal _ => []
  | .xor a b | .and a b | .or a b | .add a b => a.reads ++ b.reads
  | .not a | .left a _ | .right a _ | .rotate a _ => a.reads

theorem Term.eval_congr (term : Term) {a b : Location → UInt64} (rc : UInt64)
    (same : ∀ place ∈ term.reads, a place = b place) :
    term.eval a rc = term.eval b rc := by
  induction term with
  | read place => exact same place (by simp [reads])
  | roundConstant | literal => rfl
  | add left right l r | xor left right l r | and left right l r | or left right l r =>
    rw [eval, eval, l (fun loc h => same loc (List.mem_append_left _ h)),
      r (fun loc h => same loc (List.mem_append_right _ h))]
  | not value ih | left value _ ih | right value _ ih | rotate value _ ih =>
    rw [eval, eval, ih same]

def Term.symbolic (values : Location → WordExpr) : Term → WordExpr
  | .read place => values place
  | .roundConstant => .roundConstant
  | .literal word => .literal word
  | .add a b => .add (a.symbolic values) (b.symbolic values)
  | .xor a b => (a.symbolic values).mix (b.symbolic values)
  | .and a b => (a.symbolic values).mask (b.symbolic values)
  | .or a b => (a.symbolic values).join (b.symbolic values)
  | .not a => .not (a.symbolic values)
  | .left a count => .left (a.symbolic values) count
  | .right a count => .right (a.symbolic values) count
  | .rotate a count => (a.symbolic values).rot count

theorem Term.symbolic_eval (input : Location → UInt64) (rc : UInt64)
    (values : Location → WordExpr) (term : Term) :
    (term.symbolic values).eval input rc = term.eval (fun place => (values place).eval input rc) rc := by
  induction term <;> simp_all [symbolic, eval, WordExpr.eval]

structure Assignment where
  destination : Location
  term : Term
  deriving Repr

def replace {Word : Type} (values : Location → Word) (place : Location) (word : Word) :
    Location → Word :=
  fun next => if next = place then word else values next

def runWords (rc : UInt64) (steps : List Assignment) (values : Location → UInt64) :
    Location → UInt64 :=
  steps.foldl (fun current op => replace current op.destination (op.term.eval current rc)) values

theorem runWords_congr (rc : UInt64) (steps : List Assignment) (valid : Location → Prop)
    (supported : ∀ op ∈ steps, ∀ loc ∈ op.term.reads, valid loc) {a b : Location → UInt64}
    (same : ∀ loc, valid loc → a loc = b loc) {loc : Location} (present : valid loc) :
    runWords rc steps a loc = runWords rc steps b loc := by
  induction steps generalizing a b with
  | nil => exact same loc present
  | cons head tail ih =>
    change runWords rc tail (replace a head.destination (head.term.eval a rc)) loc =
      runWords rc tail (replace b head.destination (head.term.eval b rc)) loc
    apply ih (fun op mem => supported op (List.mem_cons_of_mem _ mem))
    intro place allowed
    unfold replace
    split
    · exact head.term.eval_congr rc (fun read mem => same read (supported head (by simp) read mem))
    · exact same place allowed

def runSymbolic (steps : List Assignment) (values : Location → WordExpr) : Location → WordExpr :=
  steps.foldl (fun current op => replace current op.destination (op.term.symbolic current)) values

theorem runSymbolic_eval (rc : UInt64) (steps : List Assignment)
    (input : Location → UInt64) (values : Location → WordExpr) (place : Location) :
    (runSymbolic steps values place).eval input rc =
      runWords rc steps (fun next => (values next).eval input rc) place := by
  induction steps generalizing values with
  | nil => rfl
  | cons head tail ih =>
    simp only [runSymbolic, runWords, List.foldl_cons]
    change (runSymbolic tail (replace values head.destination (head.term.symbolic values)) place).eval input rc =
      runWords rc tail
      (replace (fun next => (values next).eval input rc) head.destination
        (head.term.eval (fun next => (values next).eval input rc) rc)) place
    rw [ih]
    congr 2
    funext next
    simp only [replace]
    split <;> simp [Term.symbolic_eval]

def ofLanes (lane : Nat → UInt64) : State :=
  ⟨lane 0, lane 1, lane 2, lane 3, lane 4, lane 5, lane 6, lane 7, lane 8, lane 9,
   lane 10, lane 11, lane 12, lane 13, lane 14, lane 15, lane 16, lane 17, lane 18, lane 19,
   lane 20, lane 21, lane 22, lane 23, lane 24⟩

private def column (x : Nat) : WordExpr :=
  let read := fun i => WordExpr.initial (.stack i)
  ((((read x).mix (read (x + 5))).mix (read (x + 10))).mix (read (x + 15))).mix (read (x + 20))

private def theta (lane : Nat) : WordExpr :=
  let x := lane % 5
  let diff := (column ((x + 4) % 5)).mix ((column ((x + 1) % 5)).rot 1)
  (WordExpr.initial (.stack lane)).mix diff

private def rotation : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 62 | 3 => 28 | 4 => 27
  | 5 => 36 | 6 => 44 | 7 => 6 | 8 => 55 | 9 => 20
  | 10 => 3 | 11 => 10 | 12 => 43 | 13 => 25 | 14 => 39
  | 15 => 41 | 16 => 45 | 17 => 15 | 18 => 21 | 19 => 8
  | 20 => 18 | 21 => 2 | 22 => 61 | 23 => 56 | 24 => 14
  | _ => 0

private def rhoPi (x y : Nat) : WordExpr :=
  let src := (x + 3 * y) % 5 + 5 * x
  (theta src).rot (rotation src)

def roundLane (lane : Nat) : WordExpr :=
  let x := lane % 5
  let y := lane / 5
  let c := (rhoPi x y).mix ((WordExpr.not (rhoPi ((x + 1) % 5) y)).mask (rhoPi ((x + 2) % 5) y))
  if lane = 0 then c.mix .roundConstant else c

def matchesRound (steps : List Assignment) : Bool :=
  (List.range 25).all fun lane => decide
    (runSymbolic steps WordExpr.initial (.stack lane) = roundLane lane)

theorem words_eq_round {steps : List Assignment} (checked : matchesRound steps = true)
    (input : Location → UInt64) (i : Fin ROUNDS) :
    ofLanes (fun lane => runWords RC[i] steps input (.stack lane)) =
      ofLanes (fun lane => (roundLane lane).eval input RC[i]) := by
  have lane (n : Nat) (bound : n < 25) :
      runWords RC[i] steps input (.stack n) = (roundLane n).eval input RC[i] := by
    have same := List.all_eq_true.mp checked n (List.mem_range.mpr bound)
    have expr := of_decide_eq_true same
    rw [← expr, runSymbolic_eval]
    rfl
  unfold ofLanes
  congr 1 <;> apply lane <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem roundLane_eval (input : Location → UInt64) (i : Fin ROUNDS) :
    ofLanes (fun lane => (roundLane lane).eval input RC[i]) =
      round i (ofLanes (fun lane => input (.stack lane))) := by
  simp [ofLanes, roundLane, rhoPi, theta, column, rotation, WordExpr.eval,
    round, iota, chi, pi, rho,
    EthLib.Cryptography.Hash.Keccak.theta]
  all_goals rfl

theorem words_round {steps : List Assignment} (checked : matchesRound steps = true)
    (input : Location → UInt64) (i : Fin ROUNDS) :
    ofLanes (fun lane => runWords RC[i] steps input (.stack lane)) =
      round i (ofLanes (fun lane => input (.stack lane))) :=
  (words_eq_round checked input i).trans (roundLane_eval input i)

theorem identified_round {program : Option (List Assignment)}
    (checked : (program.map matchesRound).getD false = true)
    (input : Location → UInt64) (i : Fin ROUNDS) :
    ∃ steps, program = some steps ∧
      ofLanes (fun lane => runWords RC[i] steps input (.stack lane)) =
        round i (ofLanes (fun lane => input (.stack lane))) := by
  cases program with
  | none => simp at checked
  | some steps => exact ⟨steps, rfl, words_round checked input i⟩

end Crypto.Keccak256
