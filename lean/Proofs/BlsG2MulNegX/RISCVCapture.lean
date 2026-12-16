import Proofs.BlsG2MulNegX.RISCVBoundary
import Proofs.BlsG2MulNegX.RISCVContext

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

def spill (s : CPU) :=
  writeWords (writeWords s.mem (frame s).base (fun _ => s.reg 1) 1)
    ((frame s).base + 16#64) (fun i => s.reg (frameSlot (i+2)).register) 11

theorem capture (s : CPU) :
    let t := execute enter s
    t.regs = (s.put 2 (s.reg 2 - 112#64)).regs ∧ t.mem = spill s ∧ t.pc = s.pc+26#64 := by
  simp (config := {decide := true}) [enter,saved,execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.put, CPU.advance, CPU.write, CPU.reg, BitVec.add_assoc,
    spill,frame,writeWords,frameSlot,frameSlots,BitVec.sub_eq_add_neg]
  <;> rfl

#print axioms capture
end Crypto.BlsG2MulNegX.RISCV64
