import Proofs.BlsFp12Mul.ARMBorrowView
import Reference.P256PointLoadEthLib
import Proofs.P256PointLoad.ARMPaired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

open Arm64 (State)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned
  regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem writeWords_canRead writeWords_canWrite)

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

structure Resources (base : BitVec 64) where
  cpu : State
  entry : cpu.pc = base
  live : cpu.status = .Running
  callerCode : (codeImage base).CodeLoaded cpu.mem
  calleeCode : ∀ operation, (fieldImage base operation).CodeLoaded cpu.mem
  stackReserved : 224 ≤ cpu.sp.toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAligned : (inputAt cpu).base.toNat % 8 = 0
  outputAligned : (outputAt cpu).base.toNat % 8 = 0
  input : Readable cpu.mem (inputAt cpu)
  targets : Writable cpu.mem (outputAt cpu)
  targetReads : Readable cpu.mem (outputAt cpu)
  localReads : Readable cpu.mem (stackAt cpu)
  localWrites : Writable cpu.mem (stackAt cpu)
  constants : Readable cpu.mem (tableAt base)
  stackOutput : (stackAt cpu).Disjoint (outputAt cpu)
  stackShared : ∀ r ∈ protectedInputs base cpu, (stackAt cpu).Disjoint r
  outputShared : ∀ r ∈ protectedInputs base cpu, (outputAt cpu).Disjoint r
  prime : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem (tableAt base).base = primeWords
  inverse : cpu.mem.read64 ((tableAt base).base + 32#64) = 1#64
  one : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem ((tableAt base).base + 40#64) = oneWords
  encoding : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem ((tableAt base).base + 72#64) = encodingWords
  coefficient : Crypto.P256.ModAdd.ARM64.readLimbs cpu.mem ((tableAt base).base + 272#64) = coefficientWords


open Crypto.BlsFp12Mul.ARM64 (view view_mem code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (codeLoaded_iff)

theorem readLimbs_view (sc : BorrowScope) (s : State) (p : BitVec 64) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [view_mem, readLimbs, restricted_read64]

open Crypto.BlsFp12Mul.ARM64 (view_scoped)

private theorem program_held {base : Address} (c : Resources base) (i : Routine)
    (j : Nat) (fits : j < (imageAt base i).code.length) :
    (borrowScope base c.cpu).protected ((imageAt base i).base + BitVec.ofNat 64 j) := by
  have loaded : (imageAt base i).CodeLoaded c.cpu.mem := by
    cases i with
    | parent => exact c.callerCode
    | arithmetic op => exact c.calleeCode op
  let r : Region := ⟨(imageAt base i).base, (imageAt base i).code.length⟩
  have inside : r ∈ protectedInputs base c.cpu := by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    cases i with
    | parent => exact List.mem_cons_self
    | arithmetic op =>
      apply List.mem_cons_of_mem
      cases op with
      | mul => exact List.mem_cons_self
      | add => exact List.mem_cons_of_mem _ List.mem_cons_self
      | sub => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact .inl ⟨r, inside, caller_region_contains_offset r (codeLoaded_iff.mp loaded).2.1 j fits⟩

noncomputable def clipped {base : Address} (c : Resources base) : Invocation base :=
  { c with
    cpu := view (borrowScope base c.cpu) c.cpu
    callerCode := code_view c.callerCode (program_held c .parent)
    calleeCode := fun op => code_view (c.calleeCode op) (program_held c (.arithmetic op))
    permissions := view_scoped _ _
    input := ⟨c.input.valid, fun p h => restrict_byte_read
      (.inl ⟨_, List.mem_cons_self, h⟩) (c.input.read p h)⟩
    constants := ⟨c.constants.valid, fun p h => restrict_byte_read
      (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩) (c.constants.read p h)⟩
    targets := ⟨c.targets.valid, fun p h => restrict_byte_write (.inr h) (c.targets.write p h)⟩
    targetReads := ⟨c.targetReads.valid, fun p h => restrict_byte_read (.inr (.inr h)) (c.targetReads.read p h)⟩
    localReads := ⟨c.localReads.valid, fun p h => restrict_byte_read (.inr (.inl h)) (c.localReads.read p h)⟩
    localWrites := ⟨c.localWrites.valid, fun p h => restrict_byte_write (.inl h) (c.localWrites.write p h)⟩
    prime := by simpa only [readLimbs_view] using c.prime
    one := by simpa only [readLimbs_view] using c.one
    encoding := by simpa only [readLimbs_view] using c.encoding
    coefficient := by simpa only [readLimbs_view] using c.coefficient
    inverse := by simpa only [view_mem, restricted_read64] using c.inverse }

end Crypto.P256.PointLoad.ARM64
