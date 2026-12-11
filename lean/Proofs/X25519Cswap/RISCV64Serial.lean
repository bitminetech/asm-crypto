import Proofs.X25519Cswap.RISCV64Word
import Proofs.X25519Cswap.MemoryPrefix
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.X25519Cswap.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (runDecoded run_keeps_register)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.Reference (x25519Cswap)

def body : List Op := [0#64, 8#64, 16#64, 24#64].flatMap swapWord

def runPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => execute (swapWord (BitVec.ofNat 64 (8 * n))) (runPrefix s n)

private theorem execute_append (one other : List Op) (s : CPU) :
    execute (one ++ other) s = execute other (execute one s) := by
  simp only [execute, List.foldl_append]

theorem body_eq (s : CPU) : execute body s = runPrefix s 4 := by
  simp [body, runPrefix, execute_append]

private theorem word_memory (s : CPU) (n : Nat) (swap : Bool) :
    swapMemory s (BitVec.ofNat 64 (8 * n)) swap =
      exchangeSlice s.mem (wordOffset (s.reg 10) n) (wordOffset (s.reg 11) n) 1 swap := by
  cases swap <;> simp [swapMemory, exchangeSlice, wordOffset, wordAddress, memoryWord, writeWords]

structure PrefixResult (s : CPU) (n : Nat) (swap : Bool) (out : CPU) : Prop where
  memory : out.mem = exchangePrefix s.mem (s.reg 10) (s.reg 11) swap n
  left : out.reg 10 = s.reg 10
  right : out.reg 11 = s.reg 11
  mask : out.reg 12 = s.reg 12
  stack : out.reg 2 = s.reg 2
  link : out.reg 1 = s.reg 1

theorem prefix_result (s : CPU) (swap : Bool) (n : Nat) (mask : s.reg 12 = maskWord swap) :
    PrefixResult s n swap (runPrefix s n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n prior =>
    let before := runPrefix s n
    have step := swapWord_effect before (BitVec.ofNat 64 (8 * n)) swap (prior.mask.trans mask)
    refine ⟨?_, step.left.trans prior.left, step.right.trans prior.right, step.mask.trans prior.mask,
      step.stack.trans prior.stack, step.link.trans prior.link⟩
    change (execute (swapWord (BitVec.ofNat 64 (8 * n))) before).mem = _
    rw [step.memory, word_memory, show before.mem = _ from prior.memory,
      show before.reg 10 = _ from prior.left, show before.reg 11 = _ from prior.right]
    rfl

def savedRegs : List Reg :=
  [2#5, 3#5, 4#5, 8#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]

private theorem lift_execute (ops : List Op) (s : CPU) :
    runDecoded (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih (op.step s)

private theorem saved_register (s : CPU) (r : Reg) (member : r ∈ savedRegs) :
    (execute code s).reg r = s.reg r := by
  rw [← lift_execute]
  apply run_keeps_register
  have checked : savedRegs.all (fun r =>
      (code.map Crypto.AES128CTR.RISCV64.Op.core).all (fun op => decide (op.registerTarget ≠ some r))) = true := by
    decide +kernel
  intro op present
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r member) op present)

def referenceOutput (s : CPU) (swap : Bool) :=
  x25519Cswap swap
    (fun i => memoryWord s.mem (s.reg 10) i.val)
    (fun i => memoryWord s.mem (s.reg 11) i.val)

structure SerialResult (s : CPU) (swap : Bool) (out : CPU) : Prop where
  status : out.reg 10 = 0
  returns : out.pc = s.reg 1
  saved : ∀ r ∈ savedRegs, out.reg r = s.reg r
  left : ∀ i : Fin 4, memoryWord out.mem (s.reg 10) i.val = (referenceOutput s swap).1 i
  right : ∀ i : Fin 4, memoryWord out.mem (s.reg 11) i.val = (referenceOutput s swap).2 i
  frame : ∀ p, ¬(fieldRegion (s.reg 10)).Contains p → ¬(fieldRegion (s.reg 11)).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem return_effect (s : CPU) :
    let out := execute returnCode s
    out.mem = s.mem ∧ out.pc = s.reg 1 &&& 0xfffffffffffffffe#64 ∧ out.reg 10 = 0 := by
  simp (config := {decide := true}) [returnCode, statusOp, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.CPU.advance]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem serial_result (s : CPU) (swap : Bool) (layout : FieldRegions (s.reg 10) (s.reg 11))
    (link : (s.reg 1).toNat % 2 = 0) (mask : s.reg 12 = maskWord swap) :
    SerialResult s swap (execute code s) := by
  let ready := runPrefix s 4
  have effect := prefix_result s swap 4 mask
  have shape : code = body ++ returnCode := rfl
  have done : execute code s = execute returnCode ready := by
    rw [shape, execute_append, body_eq]
  obtain ⟨memory, returns, status⟩ := return_effect ready
  have finalMemory : (execute code s).mem = ready.mem := (congrArg CPU.mem done).trans memory
  have finalPC : (execute code s).pc = s.reg 1 := by
    rw [done, returns, effect.link]
    exact aligned_link _ link
  refine ⟨(congrArg (·.reg 10) done).trans status, finalPC, saved_register s, ?_, ?_, ?_⟩
  · intro i
    change memoryWord (execute code s).mem _ _ = _
    rw [finalMemory]
    rw [show ready.mem = _ from effect.memory, (exchangePrefix_words _ layout swap 4 (by decide) i).1]
    have inside := i.isLt
    cases swap <;> simp [referenceOutput, x25519Cswap, inside]
  · intro i
    change memoryWord (execute code s).mem _ _ = _
    rw [finalMemory]
    rw [show ready.mem = _ from effect.memory, (exchangePrefix_words _ layout swap 4 (by decide) i).2]
    have inside := i.isLt
    cases swap <;> simp [referenceOutput, x25519Cswap, inside]
  · intro p offA offB
    rw [finalMemory]
    rw [show ready.mem = _ from effect.memory]
    exact exchangePrefix_frame _ layout swap 4 (by decide) _ offA offB

end Crypto.X25519Cswap.RISCV64
