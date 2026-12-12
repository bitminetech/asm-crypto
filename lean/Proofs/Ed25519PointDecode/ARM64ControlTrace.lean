import Proofs.Ed25519PointDecode.ARM64DispatchTrace
import Proofs.Ed25519PointDecode.ARM64ControlReplay
import Proofs.Ed25519PointDouble.ARM64Trace

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.Poly1305.ARM64 (Replay callerEnter callerLeave)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public needsFlags checkPublicFragment)

open Crypto.Ed25519.PointDouble.ARM64 (observedCode publicReplay)

theorem FramedReplay.publicStraight {image : Program} {known : List (BitVec 5)}
    {s t outS outT : FramedCPU} {code : List Instr} {a b : List InstructionObservation}
    (first : FramedReplay image s code a outS) (second : FramedReplay image t code b outT)
    (same : PublicRegisters known s.cpu t.cpu) (flags : needsFlags code = false)
    (checked : observedCode known code = true) : a = b :=
  publicReplay first.toReplay second.toReplay same (by rw [flags]; exact fun h => nomatch h) checked

private theorem terminal_public {image : Program} {s t outS outT : State} {op : Instr}
    {a b : List InstructionObservation}
    (first : Replay image s [op] a outS) (second : Replay image t [op] b outT)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (donePC : outS.pc = outT.pc) (doneSP : outS.sp = outT.sp)
    (memory : ∀ u, dataAccesses op u = []) : a = b := by
  cases first with
  | step _ _ _ rest =>
    cases rest
    cases second with
    | step _ _ _ rest =>
      cases rest
      change [(⟨s.pc, (execute op s).pc, s.sp, (execute op s).sp, dataAccesses op s⟩ : InstructionObservation)] =
        [(⟨t.pc, (execute op t).pc, t.sp, (execute op t).sp, dataAccesses op t⟩ : InstructionObservation)]
      rw [pc, sp, donePC, doneSP, memory, memory]

theorem FramedReplay.publicBranch {image : Program} {known : List (BitVec 5)}
    {s t outS outT : FramedCPU} {code : List Instr} {op : Instr} {a b : List InstructionObservation}
    (first : FramedReplay image s (code ++ [op]) a outS)
    (second : FramedReplay image t (code ++ [op]) b outT)
    (same : PublicRegisters known s.cpu t.cpu) (flags : needsFlags code = false)
    (checked : checkPublicFragment known code = true)
    (donePC : outS.cpu.pc = outT.cpu.pc) (doneSP : outS.cpu.sp = outT.cpu.sp)
    (memory : ∀ u, dataAccesses op u = []) : a = b := by
  obtain ⟨midS, aFront, aBack, aStraight, aBranch, aAll⟩ := splitReplay first.toReplay
  obtain ⟨midT, bFront, bBack, bStraight, bBranch, bAll⟩ := splitReplay second.toReplay
  obtain ⟨front, next⟩ := replay_public aStraight bStraight same
    (by rw [flags]; exact fun h => nomatch h) checked
  rw [aAll, bAll, front, terminal_public aBranch bBranch next.pc next.stack donePC doneSP memory]

open Crypto.HMACSHA256.ARM64
  (saveCode restoreCode decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
    save_code_events restore_code_events enteredState enter_code)
open Crypto.Poly1305.ARM64
  (subImm addImm run_append reserve_locals reserveLocals release_locals releaseLocals)

theorem entry_observations (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter 352#12) s =
      frameEnterEvents s.pc s.sp 96#64 ++ [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 448#64, []⟩] := by
  unfold callerEnter
  rw [decodedEvents_append, save_code_events s 96#64 aligned frameAligned writes, enter_code s 96#64 aligned frameAligned writes]
  simp only [decodedEvents, instructionObservation, dataAccesses, subImm, List.cons.injEq, List.append_cancel_left_eq, and_true]
  have result := reserve_locals (enteredState s 96#64) 352#12
  change execute (subImm .sp .sp 352#12) (enteredState s 96#64) = _ at result
  change (⟨(enteredState s 96#64).pc, (execute (subImm .sp .sp 352#12) (enteredState s 96#64)).pc,
    (enteredState s 96#64).sp, (execute (subImm .sp .sp 352#12) (enteredState s 96#64)).sp, []⟩ :
    InstructionObservation) = _
  rw [result]
  simp [enteredState, reserveLocals, State.advancePC, State.setPC, State.writeReg64, State.writeReg]
  bv_omega

theorem exit_observations (s : State)
    (aligned : (((s.sp + 352#64) &&& 15#64) == 0#64) = true)
    (reads : ∀ i : Fin 12, s.mem.canRead (s.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerLeave 352#12) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp + 352#64, []⟩ ::
      frameReturnEvents (s.pc + 4#64) (s.sp + 352#64) 96#64 (s.mem.read64 (s.sp + 352#64 + 8#64)) := by
  have result := release_locals s 352#12
  have aligned' : (releaseLocals s 352#12).spAligned = true := aligned
  have reads' : ∀ i : Fin 12, (releaseLocals s 352#12).mem.canRead
      ((releaseLocals s 352#12).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := reads
  unfold callerLeave
  change instructionObservation (addImm .sp .sp 352#12) s ::
    decodedEvents (restoreCode 96#64) (execute (addImm .sp .sp 352#12) s) = _
  rw [result, restore_code_events _ _ aligned' reads']
  change (⟨s.pc, (execute (addImm .sp .sp 352#12) s).pc, s.sp,
    (execute (addImm .sp .sp 352#12) s).sp, []⟩ : InstructionObservation) :: _ = _
  rw [result]
  rfl

inductive Control where
  | input | initialize | positive | correction | first | second | nonzero | negative | parity
  | guardWords | guardTop | guardLow | write | status

def Control.entry : Control → BitVec 64
  | .input => 32 | .initialize => 92 | .positive => 404 | .correction => 528
  | .first => 408 | .second => 460 | .nonzero => 544 | .negative => 572 | .parity => 576
  | .guardWords => 60 | .guardTop => 72 | .guardLow => 84 | .write => 620 | .status => 704

def Control.front : Control → List Instr
  | .input => readInput ++ writeOrdinate
  | .initialize => initializeConstants
  | .positive => [selectRoot 32]
  | .correction => [selectRoot 160]
  | .first => firstCheck.take 12
  | .second => secondCheck.take 12
  | .nonzero => nonzeroCheck.take 6
  | .negative => []
  | .parity => parityCheck.take 3
  | .guardWords => rangeWords.take 2
  | .guardTop => rangeTop.take 2
  | .guardLow => rangeLow.take 1
  | .write => outputCoordinates
  | .status => success

def Control.branch : Control → Option Instr
  | .first => some (.bCond .EQ 76#64)
  | .second => some (.bCond .NE 204#64)
  | .nonzero => some (.bCond .NE 8#64)
  | .negative => some negativeZero
  | .parity => some (.bCond .EQ 32#64)
  | .guardWords => some (.bCond .NE 24#64)
  | .guardTop => some (.bCond .NE 12#64)
  | .guardLow => some (.bCond .CS 624#64)
  | _ => none

def Control.code (c : Control) : List Instr := c.front ++ c.branch.toList

def Control.inputs : Control → List (BitVec 5)
  | .input => [0]
  | .write => [19]
  | _ => []

def ControlTrace (base frame : BitVec 64) (c : Control) (argument target : BitVec 64)
    (seen : List InstructionObservation) : Prop :=
  ∃ s out, FramedReplay (program base) s c.code seen out ∧ s.cpu.pc = base + c.entry ∧
    s.cpu.sp = frame ∧ (∀ r ∈ c.inputs, s.cpu.readReg64 (.gpr r) = argument) ∧
    (c.branch.isSome = true → out.cpu.pc = base + target ∧ out.cpu.sp = frame)

set_option maxRecDepth 16000 in
private theorem control_front (c : Control) : needsFlags c.front = false ∧
    (c.branch = none → observedCode c.inputs c.front = true) ∧
    (c.branch.isSome = true → checkPublicFragment c.inputs c.front = true) := by
  cases c <;> decide +kernel

private theorem control_noAccess (c : Control) (op : Instr) (h : c.branch = some op) :
    ∀ s, dataAccesses op s = [] := by
  cases c <;> simp [Control.branch] at h <;> subst op <;> exact fun s => rfl

theorem ControlTrace.paired {base frame : BitVec 64} {c : Control} {argument target : BitVec 64}
    {a b : List InstructionObservation} (first : ControlTrace base frame c argument target a)
    (second : ControlTrace base frame c argument target b) : a = b := by
  obtain ⟨s, outS, one, pc, sp, args, finish⟩ := first
  obtain ⟨t, outT, two, pc', sp', args', finish'⟩ := second
  have same : PublicRegisters c.inputs s.cpu t.cpu := ⟨pc.trans pc'.symm, sp.trans sp'.symm,
    fun r h => (args r h).trans (args' r h).symm⟩
  have bound := control_front c
  cases branch : c.branch with
  | none =>
    simp only [Control.code, branch, Option.toList_none, List.append_nil] at one two
    exact one.publicStraight two same bound.1 (bound.2.1 branch)
  | some op =>
    have has : c.branch.isSome = true := by rw [branch]; rfl
    simp only [Control.code, branch, Option.toList_some] at one two
    exact one.publicBranch two same bound.1 (bound.2.2 has)
      ((finish has).1.trans (finish' has).1.symm) ((finish has).2.trans (finish' has).2.symm)
      (control_noAccess c op branch)

theorem ControlTrace.fixed {base frame : BitVec 64} (c : Control) (noBranch : c.branch = none)
    {argument : BitVec 64} {s out : FramedCPU} {seen : List InstructionObservation}
    (run : FramedReplay (program base) s c.code seen out) (pc : s.cpu.pc = base + c.entry)
    (sp : s.cpu.sp = frame) (args : ∀ r ∈ c.inputs, s.cpu.readReg64 (.gpr r) = argument) :
    ControlTrace base frame c argument 0 seen :=
  ⟨s, out, run, pc, sp, args, by rw [noBranch]; exact fun h => nomatch h⟩

theorem ControlTrace.branchAt {base frame : BitVec 64} (c : Control)
    {target : BitVec 64} {s out : FramedCPU} {seen : List InstructionObservation}
    (run : FramedReplay (program base) s c.code seen out) (pc : s.cpu.pc = base + c.entry)
    (sp : s.cpu.sp = frame) (noInputs : c.inputs = []) (next : out.cpu.pc = base + target)
    (stack : out.cpu.sp = frame) : ControlTrace base frame c 0 target seen := by
  refine ⟨s, out, run, pc, sp, ?_, fun _ => ⟨next, stack⟩⟩
  rw [noInputs]
  exact fun _ h => nomatch h

end Crypto.Ed25519.PointDecode.ARM64
