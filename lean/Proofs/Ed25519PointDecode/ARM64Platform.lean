import Proofs.Ed25519PointDecode.ARM64Scheduled
import Proofs.ARM64.ImportedTraceRelation
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

open Crypto.AES128CTR.ARM64 (preservesRegisters instruction_register_frame)

private def keepPlatformRegister (r : Nat) : Bool := r == 18

def platformNeutral : Instr → Bool
  | .bl .. | .tbz .. => true
  | .dataProc2 _ .LSRV rd .. => decide (rd ≠ .x18)
  | op => preservesRegisters keepPlatformRegister op

def platformState (s : State) := (s.vregs, s.fpsr, s.tpidrEl0, s.readReg64 .x18)

private theorem platform_write64 (s : State) (r : Reg) (v : BitVec 64) (away : r ≠ .x18) :
    platformState (s.writeReg64 r v) = platformState s := by
  have h := trace_read_write_reg64 s r v 18#5 (by decide)
  have h' : (s.writeReg64 r v).readReg64 .x18 = s.readReg64 .x18 := by
    simpa only [Reg.x18, if_neg away] using h
  change ((s.writeReg64 r v).vregs, (s.writeReg64 r v).fpsr, (s.writeReg64 r v).tpidrEl0,
    (s.writeReg64 r v).readReg64 .x18) = _
  rw [h']
  cases r <;> rfl

private theorem scalarPlatform (s : State) (op : Instr)
    (safe : preservesRegisters keepPlatformRegister op = true) :
    platformState (execute op s) = platformState s := by
  have h := instruction_register_frame keepPlatformRegister s op safe
  have x18 := h.regs 18#5 rfl
  unfold platformState execute
  rw [h.vectors, h.fpsr, h.threadPointer]
  exact congrArg (fun x => (s.vregs, s.fpsr, s.tpidrEl0, x)) x18

theorem execute_platform (op : Instr) (safe : platformNeutral op = true) (s : State) :
    platformState (execute op s) = platformState s := by
  cases op <;> try exact scalarPlatform s _ safe
  case bl offset =>
    change platformState (s.writeReg64 .lr (s.pc + 4#64)) = _
    exact platform_write64 _ _ _ (by decide)
  case tbz =>
    simp only [execute, execInstWithSvc]
    split <;> rfl
  case dataProc2 w kind rd rn rm =>
    cases kind <;> simp [platformNeutral, preservesRegisters] at safe
    exact (platform_write64 _ _ _ safe : platformState (s.writeReg w rd _) = _)

def allFetchesPlatform (program : Program) : Bool :=
  (List.range program.code.length).all fun offset =>
    ((program.readWordOff offset).bind Arm64.decode).all platformNeutral

theorem allFetchesPlatform_usesCode (a b : Program) (same : a.code = b.code) :
    allFetchesPlatform a = allFetchesPlatform b := by
  unfold allFetchesPlatform Program.readWordOff
  rw [same]

theorem platformOfFetch {prog : Program} {pc : BitVec 64} {op : Instr}
    (scalar : allFetchesPlatform prog = true) (fetched : prog.fetch pc = some op) :
    platformNeutral op = true := by
  unfold Program.fetch at fetched
  split at fetched
  next => contradiction
  next =>
    let offset := (pc - prog.base).toNat
    have inside : offset < prog.code.length := by
      by_contra! past
      have absent : prog.code.drop offset = [] := List.drop_eq_nil_iff.mpr past
      unfold Program.readWordOff at fetched
      split at fetched
      · contradiction
      · change (match prog.code.drop offset with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode = some op at fetched
        rw [absent] at fetched
        contradiction
    have checked := List.all_eq_true.mp scalar offset (List.mem_range.mpr inside)
    change ((prog.readWordOff offset).bind Arm64.decode).all platformNeutral = true at checked
    rw [fetched] at checked
    exact checked

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
/-- Check every decoded site of each linked scalar program for architectural
register and platform preservation, including address writeback destinations. -/
theorem routineAllPlatform (base : BitVec 64) (r : Routine) : allFetchesPlatform (imageAt base r) = true := by
  rw [allFetchesPlatform_usesCode (imageAt base r) (imageAt 0#64 r)
    (by cases r with
        | decoder => rfl
        | child op => cases op <;> rfl)]
  cases r with
  | decoder => decide +kernel
  | child op => cases op <;> decide +kernel

theorem scheduledPlatform {base : BitVec 64} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : State}
    {events : List InstructionObservation} (run : LinkedSchedule (imageAt base) env tick s events out) :
    platformState out = platformState s := by
  induction run with
  | nil => rfl
  | @step tick before _ op r _ _ _ site _ _ _ _ ih =>
    have neutral := platformOfFetch (routineAllPlatform base r) site
    have sameCPU := congrArg platformState (env.cpu tick before)
    have advance : platformState (env.advance tick before) = platformState before := sameCPU
    exact ih.trans ((execute_platform op neutral _).trans advance)

end Crypto.Ed25519.PointDecode.ARM64
