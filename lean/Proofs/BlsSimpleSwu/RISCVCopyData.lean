import Proofs.BlsSimpleSwu.RISCVCopy
import Proofs.BlsSimpleSwu.RISCVFrameReplay
import Proofs.AES128CTR.RISCV64OperandGrants

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3300000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)

def copySource (point : Bool) (s : CPU) := s.reg 2#5 + (if point then 480#64 else 288#64)
def copyTarget (point : Bool) (s : CPU) := if point then s.reg 9#5 else s.reg 2#5 + 480#64
def copyStart (point : Bool) (s : CPU) := execute (setup point) s
def copied (point : Bool) (s : CPU) := runCopy point (copyStart point s) (words point)
def setupOffset (point : Bool) : Nat := if point then 324 else 234
def bodyOffset (point : Bool) : Nat := if point then 330 else 244

structure Initialized (point : Bool) (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if point then 6#64 else 10#64)
  src : source point t = copySource point s
  dst : target t = copyTarget point s
  count : t.reg 7#5 = BitVec.ofNat 64 (words point)
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  table : t.reg 19#5 = s.reg 19#5

theorem copy_init (point : Bool) (s : CPU) : Initialized point s (copyStart point s) := by
  rw [copyStart, setup_shape]
  cases point <;> constructor <;> simp (config := {decide := true}) [execute, insn, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, reg_put, pc_put, pc_advance, reg_advance, BitVec.add_assoc,
    source, target, copySource, copyTarget, words]

structure CopyAccess (point : Bool) (s : CPU) : Prop where
  readValid : (copiedRegion (copySource point s) (words point)).Valid
  writeValid : (copiedRegion (copyTarget point s) (words point)).Valid
  apart : (copiedRegion (copyTarget point s) (words point)).Disjoint
    (copiedRegion (copySource point s) (words point))
  read : ∀ n < words point, (Access.read
    (copySource point s + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  write : ∀ n < words point, (Access.write
    (copyTarget point s + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true

variable {point : Bool} {s : CPU}

theorem CopyAccess.progress (h : CopyAccess point s) (n : Nat) (bound : n ≤ words point) :
    CopyEffect point (copyStart point s) (runCopy point (copyStart point s) n) n := by
  have a := copy_init point s
  apply copy_effect _ _ a.count _ _ _ _ bound
  · rw [a.dst]; exact h.writeValid
  · rw [a.src]; exact h.readValid
  · rw [a.src, a.dst]; exact .inr h.apart

structure Copied (point : Bool) (s t : CPU) : Prop where
  pc : t.pc = s.pc + (if point then 24#64 else 28#64)
  memory : t.mem = copyWords s.mem (copyTarget point s) (copySource point s) (words point)
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  table : t.reg 19#5 = s.reg 19#5

theorem CopyAccess.done (h : CopyAccess point s) : Copied point s (copied point s) := by
  have a := copy_init point s
  have b := h.progress _ (Nat.le_refl _)
  unfold copied
  refine ⟨?_, ?_, b.stack.trans a.stack, b.dstSaved.trans a.output, b.srcSaved.trans a.input, b.table.trans a.table⟩
  · rw [b.pc, if_pos rfl, a.pc, BitVec.add_assoc]
    cases point <;> rfl
  · rw [b.memory, a.src, a.dst, a.memory]

theorem copy_body_data (point : Bool) (s : CPU)
    (readable : (Crypto.RISCV64.Access.read (source point s) .double).permitted s.mem = true)
    (writable : (Crypto.RISCV64.Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants (body point) s := by
  let load : Op := insn (.load .double 28 (if point then 10 else 29) 0) 4
  have preserved := load.permitted_after s (Crypto.RISCV64.Access.write (s.reg 30#5) .double) writable
  have target : (load.step s).reg 30#5 = s.reg 30#5 := by
    cases point <;> simp (config := {decide := true}) [load, insn, Crypto.Poly1305.RISCV64.scalar,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have writeNext : (Crypto.RISCV64.Access.write ((load.step s).reg 30#5) .double).permitted (load.step s).mem = true := by
    rw [target]; exact preserved
  rw [body_shape]
  constructor
  · cases point <;> simpa (config := {decide := true}) [source, insn, Crypto.Poly1305.RISCV64.scalar, Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] using readable
  · cases point <;> simpa (config := {decide := true}) [DataGrants, insn, Crypto.Poly1305.RISCV64.scalar,
      Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] using writeNext

theorem copy_keeps_permitted (point : Bool) (s : CPU) (a : Access)
    (allowed : a.permitted s.mem = true) (n : Nat) :
    a.permitted (runCopy point s n).mem = true := by
  induction n with
  | zero => exact allowed
  | succ n ih => exact Crypto.AES128CTR.RISCV64.run_permitted_after (body point) (runCopy point s n) a ih

theorem CopyAccess.data (h : CopyAccess point s) (n : Nat) (bound : n < words point) :
    DataGrants (body point) (runCopy point (copyStart point s) n) := by
  have a := copy_init point s
  have b := h.progress n (by omega)
  apply copy_body_data
  · rw [b.src, a.src]
    apply copy_keeps_permitted
    rw [a.memory]
    exact h.read n bound
  · change (Access.write (target (runCopy point (copyStart point s) n)) .double).permitted (runCopy point (copyStart point s) n).mem = true
    rw [b.dst, a.dst]
    apply copy_keeps_permitted
    rw [a.memory]
    exact h.write n bound

#print axioms copy_init
#print axioms CopyAccess.progress
#print axioms CopyAccess.done
#print axioms copy_body_data
#print axioms copy_keeps_permitted
#print axioms CopyAccess.data

end Crypto.BlsSimpleSwu.RISCV64
