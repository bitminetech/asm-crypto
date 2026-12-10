import Models.BlsFpSqrtStandardImage
import Proofs.BlsFpSqrt.RISCVCompareWord
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute scalar decodeChunk)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256.RISCV64
  (HmacRoutine enterCode runOps runRange enteredFrame enteredFrame_reg enteredFrame_pc
   enteredFrame_sp enteredFrame_memory enter_frame entered_decoded reserveFrame frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

private def region (first last : Nat) : List (Array UInt8) :=
  let indexed := Crypto.BlsFpSqrt.Standard.riscvInstructions.foldl (fun (pc, code) instruction =>
    (pc + instruction.size, code ++ [(pc, instruction)])) (0, [])
  (indexed.2.filter fun (pc, _) => first ≤ pc && pc < last).map Prod.snd

def enter : List (Array UInt8) := region 0 44

def wrapped (i : Crypto.HMACSHA256.RISCV64.Op) : Op := .core (.core i)

def arguments : List Op :=
  [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2, scalar (.add 10 0 10) 2,
   scalar (.auipc 11 40960#64) 4, scalar (.addi 11 11 270#64) 4, scalar (.add 12 0 2) 2]

def entry : List Op := (enterCode .hkdfExpand).map wrapped ++ arguments

theorem entry_checked : enter.mapM decodeChunk = some entry := by decide +kernel

def squareArguments : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.add 11 0 2) 2, scalar (.addi 12 2 48#64) 2]

theorem square_checked : (region 48 54).mapM decodeChunk = some squareArguments := by decide +kernel

structure SquarePrepared (s out : CPU) : Prop where
  pc : out.pc = s.pc + 6#64
  stack : out.reg 2#5 = s.reg 2#5
  first : out.reg 10#5 = s.reg 2#5
  second : out.reg 11#5 = s.reg 2#5
  result : out.reg 12#5 = s.reg 2#5 + 48#64
  memory : out.mem = s.mem

theorem square_prepare (s : CPU) : SquarePrepared s (execute squareArguments s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  constructor <;>
    simp (config := {decide := true}) [squareArguments, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, zero, BitVec.add_assoc]

theorem wrapped_code (code : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    execute (code.map wrapped) s = runOps code s := by
  induction code generalizing s with
  | nil => rfl
  | cons head tail ih =>
    change execute (tail.map wrapped) (head.step s) = runOps tail (head.step s)
    exact ih _

private theorem same_words (m : Arm64.Memory) (base : Addr) (n : Nat) (f g : Nat → Addr)
    (same : ∀ i < n, f i = g i) : writeWords m base f n = writeWords m base g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [writeWords, ih (fun i h => same i (Nat.lt_succ_of_lt h)), same k (Nat.lt_succ_self k)]

def entered (s : CPU) : CPU := execute entry s

structure Prepared (s out : CPU) : Prop where
  pc : out.pc = s.pc + 44#64
  stack : out.reg 2#5 = s.reg 2#5 - 208#64
  memory : out.mem = writeWords s.mem (s.reg 2#5 - 112#64)
    (fun i => s.reg (frameSlot i).register) 13
  input : out.reg 10#5 = s.reg 10#5
  exponent : out.reg 11#5 = s.pc + 41264#64
  candidate : out.reg 12#5 = s.reg 2#5 - 208#64
  savedOutput : out.reg 9#5 = s.reg 11#5
  savedInput : out.reg 18#5 = s.reg 10#5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem prepare (s : CPU) : Prepared s (entered s) := by
  have captured := enter_frame .hkdfExpand s
  unfold runRange at captured
  rw [entered_decoded] at captured
  have capture : runOps (enterCode .hkdfExpand) s = enteredFrame .hkdfExpand s :=
    Option.some.inj captured
  let ready := enteredFrame .hkdfExpand s
  have saved : ready.mem = writeWords s.mem (s.reg 2#5 - 112#64)
      (fun i => s.reg (frameSlot i).register) 13 := by
    rw [enteredFrame_memory]
    have ptr : s.reg 2#5 - BitVec.ofNat 64 HmacRoutine.hkdfExpand.frameSize +
        BitVec.ofNat 64 HmacRoutine.hkdfExpand.savedOffset = s.reg 2#5 - 112#64 := by
      change s.reg 2#5 - 208#64 + 96#64 = s.reg 2#5 - 112#64
      bv_omega
    rw [ptr]
    have same : ∀ i < 13, (reserveFrame .hkdfExpand s).reg (frameSlot i).register =
        s.reg (frameSlot i).register := by
      intro i h
      have other : ∀ n : Fin 13, (frameSlot n.val).register ≠ 2#5 := by decide +kernel
      have neq : (frameSlot i).register ≠ 2#5 := other ⟨i, h⟩
      rw [reserveFrame, Crypto.RISCV64.reg_put, if_neg neq]
      split
      · rename_i zero
        rw [zero]
        exact (Crypto.RISCV64.reg_zero s).symm
      · exact Crypto.RISCV64.reg_advance _ _ _
    exact same_words _ _ _ _ _ same
  have sp : ready.reg 2#5 = s.reg 2#5 - 208#64 := enteredFrame_sp .hkdfExpand s
  have pc : ready.pc = s.pc + 28#64 := enteredFrame_pc .hkdfExpand s
  have zero : ready.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero ready
  have a0 : ready.reg 10#5 = s.reg 10#5 := enteredFrame_reg .hkdfExpand s 10 (by decide)
  have a1 : ready.reg 11#5 = s.reg 11#5 := enteredFrame_reg .hkdfExpand s 11 (by decide)
  unfold entered entry
  rw [execute_append, wrapped_code, capture]
  change Prepared s (execute arguments ready)
  constructor <;>
    simp (config := {decide := true}) [arguments, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, zero, sp, pc, saved, a0, a1, BitVec.add_assoc]

end Crypto.BlsFpSqrt.RISCV64.Standard
