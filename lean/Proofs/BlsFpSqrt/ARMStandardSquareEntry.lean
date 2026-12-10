import Proofs.BlsFpSqrt.ARMStandardPowered

namespace Crypto.BlsFpSqrt.ARM64.Standard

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

theorem square_setup_live (s : State) : (runDecoded squareSetup s).status = s.status := by
  rfl

private theorem square_setup_pc (s : State) :
    (runDecoded squareSetup s).pc = s.pc + 12#64 := by
  simp [squareSetup, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    State.advancePC, State.writeReg, State.writeReg64, BitVec.add_assoc]

theorem square_call_detailed {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    (loaded : (imageAt base .sqrt).CodeLoaded s.mem) :
    ∃ trace, Replay (imageAt base .sqrt) s squareSetup trace (runDecoded squareSetup s) ∧
      LinkedExecution (imageAt base) s (trace ++ [instructionObservation squareCall (runDecoded squareSetup s)])
        (squareEntry s) := by
  have site : s.pc = base + BitVec.ofNat 64 56 := pow.pc
  have running : (runDecoded squareSetup s).status = .Running :=
    (square_setup_live s).trans pow.live
  obtain ⟨trace, replay, args⟩ := wrapper_fragment fragments_checked.2.1 site loaded running
  have callSite : (runDecoded squareSetup s).pc = base + BitVec.ofNat 64 68 := by
    rw [square_setup_pc, pow.pc, BitVec.add_assoc]
    rfl
  have reached : (squareEntry s).status = .Running := (square_entry s pow.pc).live.trans pow.live
  have route := wrapper_step (.call _) callSite (by decide) calls_checked.2.1
    (args.keeps_code loaded) running (by simpa only [squareEntry] using reached)
  have full := args.append route
  exact ⟨trace, replay, by simpa only [squareEntry] using full⟩

theorem square_call_path {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    (loaded : (imageAt base .sqrt).CodeLoaded s.mem) :
    ∃ trace, LinkedExecution (imageAt base) s trace (squareEntry s) := by
  obtain ⟨_, _, walk⟩ := square_call_detailed c pow loaded
  exact ⟨_, walk⟩


theorem square_frame {base : Address} {s : State} (c : Invocation base) (pow : Powered c s) :
    frameAddress (squareEntry s) = (squareSpill c.cpu).base := by
  rw [frameAddress, (square_entry s pow.pc).stack, pow.stack, square_spill_base]

theorem square_pointers {base : Address} {s : State} (c : Invocation base) (pow : Powered c s) :
    (squareEntry s).readReg64 .x2 = (squareArea c.cpu).base ∧
      (squareEntry s).readReg64 .x0 = (candidateArea c.cpu).base ∧
      (squareEntry s).readReg64 .x1 = (candidateArea c.cpu).base := by
  have h := square_entry s pow.pc
  exact ⟨h.output.trans (congrArg (· + 48#64) pow.stack) |>.trans (square_base c.cpu).symm,
    h.left.trans pow.stack |>.trans (candidate_base c.cpu).symm,
    h.right.trans pow.stack |>.trans (candidate_base c.cpu).symm⟩

end Crypto.BlsFpSqrt.ARM64.Standard
