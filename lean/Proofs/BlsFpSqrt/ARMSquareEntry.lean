import Proofs.BlsFpSqrt.ARMPowered
import Proofs.BlsFp12Mul.ARMReadability

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpMul.ARM64 (TableReads Operands frameAddress tableAddress)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

def squareSpill (s : State) : Region := regionSlice (frame s) 912 32

theorem square_spill_base (s : State) : (squareSpill s).base = candidateAt s - 32#64 := by
  change s.sp - 1136#64 + 912#64 = s.sp - 192#64 - 32#64
  bv_omega

theorem keep_readable {base : Address} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Address) (width : Nat)
    (read : s.mem.canRead p width = true) : t.mem.canRead p width = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep localCode => exact Crypto.BlsFp12Mul.ARM64.local_readable _ localCode _ p width read
    | call => exact read
    | pure pureCode => rwa [pureCode.keepsMemory]

theorem keep_writable {base : Address} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Address) (width : Nat)
    (write : s.mem.canWrite p width = true) : t.mem.canWrite p width = true := by
  unfold Memory.canWrite at *
  rwa [allPerm_eq_of_perm path.keeps_permissions]

theorem square_setup_live (s : State) : (runDecoded squareArguments s).status = s.status := by
  rw [square_shape]
  rfl

private theorem square_setup_pc (s : State) :
    (runDecoded squareArguments s).pc = s.pc + 12#64 := by
  rw [square_shape]
  simp [squareSetup, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.advancePC, State.writeReg, State.writeReg64, BitVec.add_assoc]

theorem square_call_detailed {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    (loaded : (imageAt base .sqrt).CodeLoaded s.mem) :
    ∃ trace, Replay (imageAt base .sqrt) s squareArguments trace (runDecoded squareArguments s) ∧
      LinkedExecution (imageAt base) s (trace ++ [instructionObservation squareCall (runDecoded squareArguments s)])
        (squareEntry s) := by
  have site : s.pc = base + BitVec.ofNat 64 52 := pow.pc
  have running : (runDecoded squareArguments s).status = .Running :=
    (square_setup_live s).trans pow.live
  obtain ⟨trace, replay, args⟩ := wrapper_fragment fragments_checked.2.1 site loaded running
  have callSite : (runDecoded squareArguments s).pc = base + BitVec.ofNat 64 64 := by
    rw [square_setup_pc, pow.pc, BitVec.add_assoc]
    rfl
  have reached : (squareEntry s).status = .Running := (square_entry s pow.pc).live.trans pow.live
  have route := wrapper_step (.call _) callSite (by decide) calls_checked.2.1
    (args.keeps_code loaded) running (by simpa only [squareEntry, ← square_shape] using reached)
  have full := args.append route
  exact ⟨trace, replay, by simpa only [squareEntry, ← square_shape] using full⟩

theorem square_call_path {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    (loaded : (imageAt base .sqrt).CodeLoaded s.mem) :
    ∃ trace, LinkedExecution (imageAt base) s trace (squareEntry s) := by
  obtain ⟨_, _, walk⟩ := square_call_detailed c pow loaded
  exact ⟨_, walk⟩


theorem square_table {base : Address} {s : State} (c : Invocation base) (pow : Powered c s) :
    tableAddress (squareEntry s) = (modulusArea base).base := by
  rw [tableAddress, (square_entry s pow.pc).pc]
  rfl

theorem square_frame {base : Address} {s : State} (c : Invocation base) (pow : Powered c s) :
    frameAddress (squareEntry s) = (squareSpill c.cpu).base := by
  rw [frameAddress, (square_entry s pow.pc).stack, pow.stack, square_spill_base]

theorem square_pointers {base : Address} {s : State} (c : Invocation base) (pow : Powered c s) :
    (squareEntry s).readReg64 .x0 = (squareArea c.cpu).base ∧
      (squareEntry s).readReg64 .x1 = (candidateArea c.cpu).base ∧
      (squareEntry s).readReg64 .x2 = (candidateArea c.cpu).base := by
  have h := square_entry s pow.pc
  exact ⟨h.output.trans (congrArg (· + 48#64) pow.stack) |>.trans (square_base c.cpu).symm,
    h.left.trans pow.stack |>.trans (candidate_base c.cpu).symm,
    h.right.trans pow.stack |>.trans (candidate_base c.cpu).symm⟩

end Crypto.BlsFpSqrt.ARM64
