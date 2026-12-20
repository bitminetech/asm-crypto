import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketCopy
import Proofs.KzgVerifyImpl.RISCVWordReplay
import Proofs.BlsG1Uncompress.RISCVZeroReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register runDecoded)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zero_prefix)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement)
open Crypto.Kzg.VerifyImpl.RISCV64 (scalar zeroCycle)
def zeroStart := [scalar (.addi 30 24 824) 4,scalar (.addi 7 0 6) 2]
def padOut (s : CPU) := zeroLoop (execute zeroStart s) 6

def checked (p : Placement) := Placed.checkFragment p 1202 zeroStart && Placed.checkFragment p 1208 zeroCycle

theorem pad_checked {p : Placement} (placed : p ∈ riscvShaCalls) :
    checked p = true := by
  have all : (riscvShaCalls).all (checked) = true := by decide +kernel
  exact List.all_eq_true.mp all p placed

theorem zero_start (s : CPU) :
    let out := execute (zeroStart) s
    out.reg 30#5 = s.reg 24#5 + 824#64 ∧ out.reg 7#5 = 6#64 ∧
    out.mem = s.mem ∧ out.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [zeroStart, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_advance, pc_put, pc_advance, BitVec.add_assoc]

def padKeep (r : Reg) : Prop := (∀ op ∈ zeroCycle, op.registerTarget ≠ some r) ∧
    ∀ op ∈ zeroStart, op.registerTarget ≠ some r

theorem pad_effect (s : CPU) :
    let out := padOut s
    out.mem = writeWords s.mem (s.reg 24#5 + 824#64) (fun _ => 0#64) 6 ∧
    out.pc = s.pc + 18#64 ∧ ∀ r, padKeep r → out.reg r = s.reg r := by
  obtain ⟨ptr,count,m,pc⟩ := zero_start s
  have h := zero_prefix _ count 6 (by decide)
  refine ⟨h.1.trans ?_,h.2.2.2.trans ?_,fun r keep => ?_⟩
  · rw [ptr,m]
  · simp [pc,BitVec.add_assoc]
  · have loop (u : CPU) (n : Nat) : (zeroLoop u n).reg r = u.reg r := by
      induction n with
      | zero => rfl
      | succ n ih => exact (run_keeps_register zeroCycle (zeroLoop u n) r keep.1).trans ih
    exact (loop _ 6).trans (run_keeps_register (zeroStart) s r (keep.2))

#print axioms pad_checked
#print axioms zero_start
#print axioms pad_effect

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad
