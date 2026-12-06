import Proofs.KzgBlobToPoly.ARMParser

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64.Parser

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Kzg.FrFromBytes (parse status)
open Crypto.Kzg.FrFromBytes.ARM64 (encode scope stackRegion outputRegion)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_pc view_live view_sp)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8)
open Crypto.Kzg.FrSub (ScalarBytes)

theorem digest_view (region : BorrowScope) (m : Arm64.Memory) (p : Word) :
    digestAt (restrictMem region m) p = digestAt m p := by
  simp only [digestAt, AES128GHASH.RV64.octets, restricted_read8]

structure Effect (s out : State) : Prop where
  status : out.readReg64 .x0 = status (digestAt s.mem (s.readReg64 .x1))
  bytes : match parse (digestAt s.mem (s.readReg64 .x1)) with
    | some expected => encode (readLimbs out.mem (outputRegion s).base) = expected
    | none => ∀ p, (outputRegion s).Contains p → out.mem.cells p = s.mem.cells p
  returned : out.pc = s.readReg64 .lr
  live : out.status = .Running
  abi : ModeledCPUABI s out
  frame : ∀ p, ¬(stackRegion s).Contains p → ¬(outputRegion s).Contains p →
    out.mem.cells p = s.mem.cells p

set_option maxRecDepth 16000 in
theorem Execution.effect {base : Word} {s out : State} {events : List InstructionObservation}
    {h : Passing base s} (run : Execution h events out) : Effect s out := by
  have result := run.result
  have memory := result.bytes
  change (match parse (digestAt (restrictMem (scope base s) s.mem) (s.readReg64 .x1)) with
    | some expected =>
      encode (readLimbs (restrictMem (scope base s) out.mem) (outputRegion s).base) = expected
    | none => ∀ p, (outputRegion s).Contains p →
      (restrictMem (scope base s) out.mem).cells p = (restrictMem (scope base s) s.mem).cells p) at memory
  rw [digest_view] at memory
  refine ⟨?_, ?_, result.returns, result.running, ?_, ?_⟩
  · have supplied := result.status
    change out.readReg64 .x0 = status (digestAt (restrictMem (scope base s) s.mem) (s.readReg64 .x1))
      at supplied
    rwa [digest_view] at supplied
  · cases parsed : parse (digestAt s.mem (s.readReg64 .x1)) with
    | some expected =>
      rw [parsed, readLimbs_view] at memory
      exact memory
    | none =>
      rw [parsed] at memory
      intro p held
      have wrote : (scope base s).exclusive p := .inr held
      simpa only [cells_view_exclusive _ _ _ wrote] using memory p held
  · exact ⟨result.abi.nonvolatile, result.abi.stack, result.abi.vectors, result.abi.fpsr, result.abi.threadPointer⟩
  · intro p awayStack awayOutput
    exact run.frame p (fun seen => seen.elim awayStack awayOutput)

end Crypto.Kzg.BlobToPoly.ARM64.Parser
