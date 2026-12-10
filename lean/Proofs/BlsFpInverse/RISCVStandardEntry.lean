import Proofs.BlsFpInverse.RISCVStandardLink
import Proofs.HMACSHA256.RISCV64Frame
import Proofs.X25519Add.RISCV64Frames

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard
set_option maxRecDepth 20000

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op execute scalar decodeChunk)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256.RISCV64
  (HmacRoutine enterCode runOps runRange enteredFrame enteredFrame_reg enteredFrame_pc
   enteredFrame_sp enteredFrame_memory enter_frame entered_decoded reserveFrame frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

def wrapped (i : Crypto.HMACSHA256.RISCV64.Op) : Op := .core (.core i)

def arguments : List Op :=
  [scalar (.add 12 0 11) 2, scalar (.auipc 11 40960#64) 4, scalar (.addi 11 11 1970#64) 4,
   scalar (.addi 0 0 0) 2, scalar (.addi 0 0 0) 2,
   scalar (.auipc 1 53248#64) 4]

def entry : List Op := (enterCode .key).map wrapped ++ arguments

theorem entry_checked : (riscvInstructions.take 20).mapM decodeChunk = some entry := by decide +kernel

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
  pc : out.pc = s.pc + 46#64
  stack : out.reg 2#5 = s.reg 2#5 - 112#64
  memory : out.mem = writeWords s.mem (s.reg 2#5 - 112#64)
    (fun i => s.reg (frameSlot i).register) 13
  output : out.reg 12#5 = s.reg 11#5
  input : out.reg 10#5 = s.reg 10#5
  exponent : out.reg 11#5 = s.pc + 42960#64
  callAnchor : out.reg 1#5 = s.pc + 53290#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem prepare (s : CPU) : Prepared s (entered s) := by
  have captured := enter_frame .key s
  unfold runRange at captured
  rw [entered_decoded] at captured
  have capture : runOps (enterCode .key) s = enteredFrame .key s :=
    Option.some.inj captured
  let ready := enteredFrame .key s
  have saved : ready.mem = writeWords s.mem (s.reg 2#5 - 112#64)
      (fun i => s.reg (frameSlot i).register) 13 := by
    rw [enteredFrame_memory]
    have ptr : s.reg 2#5 - BitVec.ofNat 64 HmacRoutine.key.frameSize +
        BitVec.ofNat 64 HmacRoutine.key.savedOffset = s.reg 2#5 - 112#64 := by
      change s.reg 2#5 - 112#64 + 0#64 = s.reg 2#5 - 112#64
      bv_omega
    rw [ptr]
    have same : ∀ i < 13, (reserveFrame .key s).reg (frameSlot i).register =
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
  have sp : ready.reg 2#5 = s.reg 2#5 - 112#64 := enteredFrame_sp .key s
  have pc : ready.pc = s.pc + 28#64 := enteredFrame_pc .key s
  have zero : ready.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero ready
  have a0 : ready.reg 10#5 = s.reg 10#5 := enteredFrame_reg .key s 10 (by decide)
  have a1 : ready.reg 11#5 = s.reg 11#5 := enteredFrame_reg .key s 11 (by decide)
  unfold entered entry
  rw [execute_append, wrapped_code, capture]
  change Prepared s (execute arguments ready)
  constructor <;>
    simp (config := {decide := true}) [arguments, execute, Op.step, scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, zero, sp, pc, saved, a0, a1, BitVec.add_assoc]

def powAt (base : Addr) : Addr := base + BitVec.ofInt 64 riscvPowDelta

def powerEntry (s : CPU) : CPU :=
  { (entered s).put 1#5 (s.pc + 50#64) with pc := powAt s.pc }

theorem link_effect (s : CPU) (aligned : s.pc.toNat % 2 = 0) :
    linkStep (entered s) = powerEntry s := by
  have facts := prepare s
  have anchor : s.pc + 53290#64 + linkImmediate.signExtend 64 = powAt s.pc := by
    rw [show linkImmediate.signExtend 64 = (-1850#64) by decide]
    rw [BitVec.add_assoc, show 53290#64 + (-1850#64) = BitVec.ofInt 64 riscvPowDelta by decide]
    rfl
  have targetAligned : (powAt s.pc).toNat % 2 = 0 := by
    unfold powAt riscvPowDelta
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, aligned]
    decide
  unfold linkStep powerEntry
  have mask : powAt s.pc &&& ~~~1#64 = powAt s.pc :=
    Crypto.HMACSHA256.RISCV64.aligned_link _ targetAligned
  rw [facts.pc, facts.callAnchor, anchor, mask]
  rw [BitVec.add_assoc]
  rfl

end Crypto.BlsFpInverse.RISCV64.Standard
