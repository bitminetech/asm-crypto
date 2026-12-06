import Proofs.SHA512OneShot.RISCV64BlockInputCursor

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.SHA512Block.RISCV64

/-- One visit of the native compressor body and its shared backward latch.
The state begins at the linked two-instruction setup after the entry guard. -/
def runBlock (s : CPU) : CPU :=
  execute oneBlockTail (blockCore (execute blockSetup s))

private def repeatStep (step : CPU → CPU) : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => repeatStep step n (step s)

private theorem repeatStep_zero (step : CPU → CPU) (s : CPU) : repeatStep step 0 s = s := rfl

private theorem repeatStep_succ (step : CPU → CPU) (n : Nat) (s : CPU) :
    repeatStep step (n + 1) s = repeatStep step n (step s) := rfl

abbrev runBlocks := repeatStep runBlock

theorem runBlocks_zero (s : CPU) : runBlocks 0 s = s := repeatStep_zero runBlock s

theorem runBlocks_succ (n : Nat) (s : CPU) : runBlocks (n + 1) s = runBlocks n (runBlock s) :=
  repeatStep_succ runBlock n s

/-- Internal representation of the operands seen by each compressor body. -/
def LoopInputs : List Block → CPU → Prop
  | [], _ => True
  | b :: rest, s => CoreInput (execute blockSetup s) b ∧ LoopInputs rest (runBlock s)

private theorem hashWord (s : CPU) (i : Fin 8) :
    (inputHash s).words.get i =
      s.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> simp [inputHash, State.words] <;> rfl

private theorem words_inj {s t : State} (same : s.words = t.words) : s = t := by
  cases s
  cases t
  simpa [State.words] using same

set_option maxRecDepth 8192 in
theorem runBlock_hash (s : CPU) (block : Block)
    (ready : CoreInput (execute blockSetup s) block) (remaining : Nat)
    (fit : remaining < 2 ^ 64) (count : s.reg 12#5 = BitVec.ofNat 64 (remaining + 1)) :
    inputHash (runBlock s) = compress block (inputHash s) := by
  let initialized := execute blockSetup s
  have setup := blockSetup_effect s
  have target : initialized.reg 10#5 = s.reg 10#5 := setup.2.2.2.2 _ (by decide) (by decide)
  have count' : initialized.reg 12#5 = BitVec.ofNat 64 (remaining + 1) :=
    (setup.2.2.2.2 _ (by decide) (by decide)).trans count
  have after := blockLatch_effect initialized block ready remaining fit count'
  have prime : inputHash initialized = inputHash s := by
    apply words_inj
    apply Vector.ext
    intro i inside
    change (inputHash initialized).words.get ⟨i, inside⟩ = (inputHash s).words.get ⟨i, inside⟩
    rw [hashWord, hashWord, target, setup.2.2.2.1]
  apply words_inj
  apply Vector.ext
  intro i inside
  change (inputHash (runBlock s)).words.get ⟨i, inside⟩ = (compress block (inputHash s)).words.get ⟨i, inside⟩
  rw [hashWord]
  rw [show (runBlock s).mem = (blockCore initialized).mem from after.2.1,
      show (runBlock s).reg 10#5 = initialized.reg 10#5 from after.2.2.2.2,
      blockCore_reference initialized block ready ⟨i, inside⟩, prime]

private theorem loopInputs_cons (block : Block) (rest : List Block) (s : CPU) :
    LoopInputs (block :: rest) s ↔ CoreInput (execute blockSetup s) block ∧ LoopInputs rest (runBlock s) :=
  Iff.rfl

private theorem foldStep (tail : List Block) (block : Block) (s u v : State)
    (body : u = compress block s)
    (later : v = tail.foldl (fun state b => compress b state) u) :
    v = (block :: tail).foldl (fun state b => compress b state) s := by
  rw [later, body, List.foldl_cons]

private theorem runBlock_remaining (s : CPU) (block : Block) (remaining : Nat)
    (core : CoreInput (execute blockSetup s) block)
    (fit : remaining < 2^64) (count : s.reg 12#5 = BitVec.ofNat 64 (remaining + 1)) :
    (runBlock s).reg 12#5 = BitVec.ofNat 64 remaining := by
  have setup := blockSetup_effect s
  have atCore : (execute blockSetup s).reg 12#5 = BitVec.ofNat 64 (remaining + 1) :=
    (setup.2.2.2.2 _ (by decide) (by decide)).trans count
  exact (blockLatch_effect (execute blockSetup s) block core remaining fit atCore).2.2.1

attribute [local irreducible] runBlock LoopInputs

set_option maxRecDepth 8192 in
theorem runBlocks_hash (blocks : List Block) (s : CPU) (ready : LoopInputs blocks s)
    (fit : blocks.length < 2 ^ 64) (count : s.reg 12#5 = BitVec.ofNat 64 blocks.length) :
    inputHash (runBlocks blocks.length s) =
      blocks.foldl (fun state block => compress block state) (inputHash s) := by
  induction blocks generalizing s with
  | nil =>
    rw [List.length_nil, runBlocks_zero, List.foldl_nil]
  | cons block rest ih =>
    obtain ⟨core, remaining⟩ := (loopInputs_cons block rest s).mp ready
    have tailFit : rest.length < 2 ^ 64 := Nat.lt_of_succ_lt fit
    have number : s.reg 12#5 = BitVec.ofNat 64 (rest.length + 1) := count
    have reduced := runBlock_remaining s block rest.length core tailFit number
    have done := ih (runBlock s) remaining tailFit reduced
    have current := runBlock_hash s block core rest.length tailFit number
    rw [List.length_cons, runBlocks_succ]
    exact foldStep rest block (inputHash s) (inputHash (runBlock s)) _ current done

end Crypto.SHA512OneShot.RISCV64
