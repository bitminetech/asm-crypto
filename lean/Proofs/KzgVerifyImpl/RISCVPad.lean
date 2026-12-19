import Proofs.KzgVerifyImpl.RISCVWordReplay
import Proofs.BlsG1Uncompress.RISCVZeroReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register runDecoded)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zero_prefix)
open Crypto.HMACSHA256.ARM64 (writeWords)

def padOffset (second : Bool) : Addr := if second then 824 else 392
def padPC (second : Bool) : Nat := if second then 384 else 232
def zeroStart (second : Bool) := startZero (padOffset second)
def padOut (second : Bool) (s : CPU) := zeroLoop (execute (zeroStart second) s) 6

theorem pad_checked (second : Bool) :
    checkFragment (padPC second) (zeroStart second) = true ∧
    checkFragment (padPC second + 6) zeroCycle = true := by
  cases second <;> decide +kernel

theorem zero_start (second : Bool) (s : CPU) :
    let out := execute (zeroStart second) s
    out.reg 30#5 = s.reg 20#5 + padOffset second ∧ out.reg 7#5 = 6#64 ∧
    out.mem = s.mem ∧ out.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [zeroStart, startZero, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance, pc_put, pc_advance, BitVec.add_assoc]

def padKeep (r : Reg) : Prop := (∀ op ∈ zeroCycle, op.registerTarget ≠ some r) ∧
    ∀ b : Bool, ∀ op ∈ zeroStart b, op.registerTarget ≠ some r

theorem pad_effect (second : Bool) (s : CPU) :
    let out := padOut second s
    out.mem = writeWords s.mem (s.reg 20#5 + padOffset second) (fun _ => 0#64) 6 ∧
    out.pc = s.pc + 18#64 ∧ ∀ r, padKeep r → out.reg r = s.reg r := by
  obtain ⟨ptr,count,m,pc⟩ := zero_start second s
  have h := zero_prefix _ count 6 (by decide)
  refine ⟨h.1.trans ?_,h.2.2.2.trans ?_,fun r keep => ?_⟩
  · rw [ptr,m]
  · simp [pc,BitVec.add_assoc]
  · have loop (u : CPU) (n : Nat) : (zeroLoop u n).reg r = u.reg r := by
      induction n with
      | zero => rfl
      | succ n ih => exact (run_keeps_register zeroCycle (zeroLoop u n) r keep.1).trans ih
    exact (loop _ 6).trans (run_keeps_register (zeroStart second) s r (keep.2 second))

#print axioms pad_checked
#print axioms zero_start
#print axioms pad_effect

end Crypto.Kzg.VerifyImpl.RISCV64
