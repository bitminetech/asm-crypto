import Proofs.BlsG1Uncompress.ARMPairedSerial
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFp6Inverse.ARMSavedFrame

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

structure Result {base : Address} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = status (inputBytes c.cpu)
  returned : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  resultPoint : ∀ p, reference (inputBytes c.cpu) = some p → pointBytes c.cpu out = p
  rejected : reference (inputBytes c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

abbrev Platform (s t : State) := Crypto.AES128CTR.ARM64.RegisterFrame (fun n => n == 18) s t

theorem serial_abi {base : Address} (c : Invocation base) {s : State}
    (result : SerialResult c s) (platform : Platform c.cpu s) : ModeledCPUABI c.cpu s := by
  have full := Crypto.BlsFp6Inverse.ARM64.register_frame_of_saved platform result.saved
  refine ⟨?_, result.stack, full.vectors, full.fpsr, full.threadPointer⟩
  funext i
  have covers : ∀ k : Fin 13, Crypto.BlsFp6Mul.ARM64.keepPlatform (BitVec.ofNat 5 (18 + k.val)).toNat = true ∨
      BitVec.ofNat 5 (18 + k.val) = 30#5 := by decide +kernel
  rcases covers i with selected | link
  · exact full.regs _ selected
  · change s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) = c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
    rw [link]
    exact result.saved ⟨1, by decide⟩

theorem realize {base : Address} (c : Invocation base) (env : c.Environment)
    {s : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu events s) (result : SerialResult c s)
    (platform : Platform c.cpu s) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨out, scheduled, cpu, memory⟩ := path.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have words (off : Nat) (fits : off + 48 ≤ 144) :
      readWords out.mem (outputCoordinate c.cpu off).base = readWords s.mem (outputCoordinate c.cpu off).base := by
    apply words_of_same_cells (outputCoordinate c.cpu off)
      (regionSlice_valid _ off 48 c.outputValid fits) (Nat.le_refl 48)
    intro p held
    exact (memory p (.inr (.inl (regionSlice_inside _ off 48 c.outputValid fits p held)))).symm
  have point : pointBytes c.cpu out = pointBytes c.cpu s := by
    have x := words 0 (by decide)
    have y := words 48 (by decide)
    have z := words 96 (by decide)
    simp only [outputCoordinate, Crypto.HMACSHA256.regionSlice, BitVec.add_zero] at x y z
    simp only [pointBytes, x, y, z]
  have returnedABI := modeled_abi_of_projection c.cpu c.cpu s out rfl cpu (serial_abi c result platform)
  have status : s.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun state : State => state.readReg64 .x0) cpu
  refine ⟨out, scheduled, ⟨status.symm.trans result.status, ?_, returnedABI, ?_, ?_, ?_, ?_⟩,
    path.borrowed_accesses c.permissions⟩
  · exact (congrArg State.pc cpu).symm.trans result.returned
  · exact (congrArg State.status cpu).symm.trans result.live
  · intro p ref
    exact point.trans (result.resultPoint p ref)
  · intro ref p held
    exact (memory p (.inr (.inl held))).symm.trans (result.rejected ref p held)
  · intro p held awayFrame awayOutput
    exact (memory p held).symm.trans (result.frame p awayFrame awayOutput)

end Crypto.BlsG1Uncompress.ARM64
