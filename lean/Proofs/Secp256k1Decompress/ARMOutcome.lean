import Proofs.Secp256k1Decompress.ARMNative
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgFrPow.ARMFPCR
namespace Crypto.Secp256k1.Decompress.ARM64

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI SameCellsOn
  nonvolatile observedAccessEvent projection_read64 caller_region_contains_offset read8_of_cell)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (callerLeave modeled_abi_from_saved)
open Crypto.Baseline

set_option maxRecDepth 23000
set_option maxHeartbeats 240000

def codeRegion (base : Address) (r : Image) : Region :=
  ⟨(imagesAt base r).base, (imagesAt base r).code.length⟩

def borrowScope (base : BitVec 64) (s : State) : BorrowScope where
  shared p := (∃ r : Image, (codeRegion base r).Contains p) ∨
    (inputBuffer s).Contains p ∨ (modulusTable base).Contains p ∨
    (sevenTable base).Contains p ∨ (exponentTable base).Contains p ∨
    (affineModulusTable base).Contains p ∨ (affineExponentTable base).Contains p
  exclusive p := (stackBuffer s).Contains p ∨ (outputBuffer s).Contains p

structure Call (base : BitVec 64) where
  cpu : State
  invocation : Invocation base cpu
  codeExtent : ∀ r, (codeRegion base r).Valid
  separated : ∀ p, (borrowScope base cpu).exclusive p → ¬(borrowScope base cpu).shared p
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem

abbrev Call.Environment {base : Address} (c : Call base) := BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)


attribute [local irreducible] reference inputBytes

theorem agrees.transfer {s : State} {x y : BitVec 64} {m n : Arm64.Memory}
    (before : agrees s x m) (status : y = x) (valid : (outputBuffer s).Valid)
    (cells : ∀ p, (outputBuffer s).Contains p → n.cells p = m.cells p) :
    agrees s y n := by
  exact matchesOutput.transfer before status valid rfl cells

attribute [local irreducible] agrees

structure Outcome {base : BitVec 64} (c : Call base) (out : State) : Prop where
  functional : agrees c.cpu (out.readReg64 .x0) out.mem
  stack : out.sp = c.cpu.sp
  returns : out.pc = c.cpu.readReg64 .lr
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

end Crypto.Secp256k1.Decompress.ARM64
