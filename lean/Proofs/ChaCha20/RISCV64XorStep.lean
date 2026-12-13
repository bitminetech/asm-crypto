import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.RISCV64Block
import Proofs.ChaCha20.XorMemory

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Width Instruction)
open Crypto.HMACSHA256.RISCV64 (HmacRoutine)
open Crypto.ARM64.Imported (read8_of_cell)

def xorScalar (op : Crypto.RISCV64.Op) (n : Nat := 4) : Op := .core (.scalar ⟨op, n⟩)
def xorMove (d r : Reg) : Op := xorScalar (.add d 0#5 r) 2

def inputSetup : List Op :=
  [xorMove 9#5 10#5, xorMove 18#5 11#5, xorMove 19#5 12#5, xorMove 20#5 13#5, xorMove 21#5 14#5, xorMove 22#5 15#5]

def xorEnter : List Op := (Crypto.HMACSHA256.RISCV64.enterCode .entry).map .core ++ inputSetup

def xorSuccess : Op := xorScalar (.addi 10#5 0#5 0#64) 2

def xorReturn : List Op := xorSuccess :: (Crypto.HMACSHA256.RISCV64.returnCode .entry).map .core

def inputGuard : Op := xorScalar (.branch .eq 22#5 0#5 100#64)

def localBlockCall : Op := .core (.jal 1#5 (-1040#64))

def counterSlot : Addr := 168#64

def blockArguments : List Op :=
  [xorMove 10#5 9#5, xorScalar (.store .word 19#5 2#5 counterSlot) 2,
   xorScalar (.addi 11#5 2#5 counterSlot) 2, xorMove 12#5 18#5, xorMove 13#5 2#5]

def chooseChunk : List Op := [
  .addImmediateWord 19#5 19#5 1#32 2, xorScalar (.addi 5#5 0#5 64#64),
  xorMove 6#5 22#5, xorScalar (.branch .ltu 22#5 5#5 6#64), xorMove 6#5 5#5,
  .core (.sub 22#5 22#5 6#5), xorMove 7#5 2#5]

def guardCopyWord : List Op := [xorScalar (.addi 5#5 0#5 8#64) 2, xorScalar (.branch .ltu 6#5 5#5 30#64)]

def guardCopyByte : Op := xorScalar (.branch .eq 6#5 0#5 (-70#64))

inductive CopyWidth where
  | word
  | byte
  deriving DecidableEq

def CopyWidth.bytes : CopyWidth → Nat
  | .word => 8
  | .byte => 1

private def CopyWidth.width : CopyWidth → Width
  | .word => .double
  | .byte => .byte

def CopyWidth.copy (w : CopyWidth) : List Op :=
  let n := BitVec.ofNat 64 w.bytes
  [xorScalar (.load w.width 28#5 20#5 0#64), xorScalar (.load w.width 29#5 7#5 0#64),
   xorScalar (.xor 28#5 28#5 29#5), xorScalar (.store w.width 28#5 21#5 0#64),
   xorScalar (.addi 20#5 20#5 n) 2, xorScalar (.addi 7#5 7#5 n) 2,
   xorScalar (.addi 21#5 21#5 n) 2, xorScalar (.addi 6#5 6#5 (-n)) 2,
   xorScalar (.jump (if w = .word then -30#64 else -28#64)) 2]

private def bytesAt (start stop : Nat) (code : List Op) : Prop :=
  (xorCode.map fun sites => (sites.filter fun (off, _) => start + 10 ≤ off && off < stop + 10).map Prod.snd) = some code

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem xor_fragments :
    bytesAt 0 0x28 xorEnter ∧ bytesAt 0x28 0x2c [inputGuard] ∧
    bytesAt 0x2c 0x3a (blockArguments ++ [localBlockCall]) ∧
    bytesAt 0x3a 0x4e chooseChunk ∧ bytesAt 0x4e 0x54 guardCopyWord ∧
    bytesAt 0x54 0x6e (CopyWidth.word.copy) ∧ bytesAt 0x6e 0x72 [guardCopyByte] ∧
    bytesAt 0x72 0x8c (CopyWidth.byte.copy) ∧ bytesAt 0x8c 0xac xorReturn := by
  unfold bytesAt
  decide +kernel

def source (s : CPU) : Addr := s.reg 20#5
def target (s : CPU) : Addr := s.reg 21#5
def scratch (s : CPU) : Addr := s.reg 7#5
def leftInChunk (s : CPU) : Addr := s.reg 6#5

def CopyWidth.memory (w : CopyWidth) (s : CPU) : Arm64.Memory :=
  match w with
  | .word => xorWord s.mem (source s) (scratch s) (target s)
  | .byte => xorByte s.mem (source s) (scratch s) (target s)

private theorem xor8_low (a b : BitVec 8) :
    ((a.setWidth 64) ^^^ (b.setWidth 64)).setWidth 8 = a ^^^ b := by bv_kernel

set_option maxHeartbeats 4200000 in
theorem copy_step (w : CopyWidth) (s : CPU) :
    let t := execute w.copy s
    t.mem = w.memory s ∧ source t = source s + BitVec.ofNat 64 w.bytes ∧
    target t = target s + BitVec.ofNat 64 w.bytes ∧ scratch t = scratch s + BitVec.ofNat 64 w.bytes ∧
    leftInChunk t = leftInChunk s - BitVec.ofNat 64 w.bytes ∧
    t.pc = s.pc + (if w = .word then -6#64 else -4#64) ∧
    (∀ r, r ≠ 6#5 → r ≠ 7#5 → r ≠ 20#5 → r ≠ 21#5 → r ≠ 28#5 → r ≠ 29#5 → t.reg r = s.reg r) := by
  cases w <;>
    simp (config := { decide := true }) [CopyWidth.copy, CopyWidth.width, CopyWidth.bytes,
      CopyWidth.memory, execute, xorScalar, Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Width.load, Width.store, source, target, scratch, leftInChunk, xorWord, xorByte, xor8_low,
      BitVec.add_assoc, BitVec.sub_eq_add_neg, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Vector.getElem_set, BitVec.toNat_inj]
  all_goals
    repeat' apply And.intro
    all_goals first
      | rfl
      | intro r h6 h7 h20 h21 h28 h29
        have h (k : Nat) (fits : k < 32) (ne : r ≠ BitVec.ofNat 5 k) : r.toNat ≠ k := by
          intro eq
          apply ne
          exact BitVec.eq_of_toNat_eq (by rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits])
        by_cases zero : r = 0#5 <;> simp_all [(h 6 (by decide) h6).symm, (h 7 (by decide) h7).symm,
          (h 20 (by decide) h20).symm, (h 21 (by decide) h21).symm,
          (h 28 (by decide) h28).symm, (h 29 (by decide) h29).symm]
      | simp [xor8_low, BitVec.sub_eq_add_neg]

theorem transferred_bytes (w : CopyWidth) (s : CPU) :
    XorWrites (source s) (scratch s) (target s) w.bytes s.mem (execute w.copy s).mem := by
  rw [(copy_step w s).1]
  cases w
  · exact singleWordWrites _ _ _ _
  · exact singleByteWrites _ _ _ _

end Crypto.ChaCha20.RISCV64
