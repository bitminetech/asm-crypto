import Proofs.Ed25519PointMul.ARM64PairedChildren
import Proofs.Ed25519PointMul.ARM64Loop

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (observeDecoded scalarAddress)
open Crypto.HMACSHA256.ARM64 (savedRegister)

private theorem doubleDispatch (s t : State) (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    observeDecoded (mulDoubleArgs ++ [.bl doubleDelta]) s =
      observeDecoded (mulDoubleArgs ++ [.bl doubleDelta]) t := by
  simp (config := {decide := true}) [observeDecoded, mulDoubleArgs, instructionObservation, dataAccesses,
    execInstWithSvc, execAddSubImm, evalAddSub, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
    State.readReg64, State.readReg, RegFile.write, RegFile.read, pc, stack]

private theorem addDispatch (s t : State) (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    observeDecoded (mulAddArgs ++ [.bl addDelta]) s =
      observeDecoded (mulAddArgs ++ [.bl addDelta]) t := by
  simp (config := {decide := true}) [observeDecoded, mulAddArgs, instructionObservation, dataAccesses,
    execInstWithSvc, execAddSubImm, evalAddSub, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
    State.readReg64, State.readReg, RegFile.write, RegFile.read, pc, stack]

set_option maxHeartbeats 1500000 in
theorem roundTraceEqual {base : Word} {s t : State} {i : Fin 256} {e f : List InstructionObservation}
    (traceS : RoundTrace base s i e) (traceT : RoundTrace base t i f)
    (stack : s.sp = t.sp) (scalar : s.readReg64 .x20 = t.readReg64 .x20) : e = f := by
  obtain ⟨sPC, sIdx, ds, adds, sd, sa, fs, ms, dsEntry, asEntry, dsRet, asRet, dsTrace, asTrace, se⟩ := traceS
  obtain ⟨tPC, tIdx, dt, at', td, ta, ft, mt, dtEntry, atEntry, dtRet, atRet, dtTrace, atTrace, te⟩ := traceT
  have here : s.pc = t.pc := sPC.trans tPC.symm
  have afterDPC : ds.pc = dt.pc := dsRet.pc.trans ((congrArg (· + 12#64) here).trans dtRet.pc.symm)
  have afterDSP : ds.sp = dt.sp := dsRet.sp.trans (stack.trans dtRet.sp.symm)
  have afterASP : adds.sp = at'.sp := asRet.sp.trans (afterDSP.trans atRet.sp.symm)
  have dblLink : sd.cpu.readReg64 .lr = base + 220#64 := by
    rw [dsEntry, (doubleArguments s).link, sPC, BitVec.add_assoc]
    rfl
  have addLink : sa.cpu.readReg64 .lr = base + 236#64 := by
    rw [asEntry, (addArguments ds).link, dsRet.pc, sPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have dblSame : PointDouble.ARM64.SamePublic sd td := by
    have a := doubleArguments s
    have b := doubleArguments t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dsEntry, dtEntry, a.stack, b.stack, stack]
    · change sd.cpu.readReg64 .x0 = td.cpu.readReg64 .x0
      rw [dsEntry, dtEntry, a.x0, b.x0, stack]
    · change sd.cpu.readReg64 .x1 = td.cpu.readReg64 .x1
      rw [dsEntry, dtEntry, a.x1, b.x1, stack]
    · rw [dsEntry, dtEntry, a.link, b.link, here]
  have addSame : PointAdd.ARM64.SamePublic sa ta := by
    have a := addArguments ds
    have b := addArguments dt
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [asEntry, atEntry, a.stack, b.stack, afterDSP]
    · change sa.cpu.readReg64 .x0 = ta.cpu.readReg64 .x0
      rw [asEntry, atEntry, a.x0, b.x0, afterDSP]
    · change sa.cpu.readReg64 .x1 = ta.cpu.readReg64 .x1
      rw [asEntry, atEntry, a.x1, b.x1, afterDSP]
    · change sa.cpu.readReg64 .x2 = ta.cpu.readReg64 .x2
      rw [asEntry, atEntry, a.x2 rfl, b.x2 rfl, afterDSP]
    · rw [asEntry, atEntry, a.link, b.link, afterDPC]
  obtain ⟨dE, dRun, dShape⟩ := dsTrace.proof
  obtain ⟨dF, dOther, dOtherShape⟩ := dtTrace.proof
  obtain ⟨aE, aRun, aShape⟩ := asTrace.proof
  obtain ⟨aF, aOther, aOtherShape⟩ := atTrace.proof
  have dblEq := doublePaired dblSame dblLink dRun dOther dsTrace.returned dtTrace.returned
  have addEq := addPaired addSame addLink aRun aOther asTrace.returned atTrace.returned
  have scalarEq : scalarAddress adds = scalarAddress at' := by
    unfold scalarAddress
    have a20 : adds.readReg64 .x20 = s.readReg64 .x20 :=
      (asRet.regs ⟨3, by decide⟩ (by decide)).trans (dsRet.regs ⟨3, by decide⟩ (by decide))
    have b20 : at'.readReg64 .x20 = t.readReg64 .x20 :=
      (atRet.regs ⟨3, by decide⟩ (by decide)).trans (dtRet.regs ⟨3, by decide⟩ (by decide))
    have a21 : adds.readReg64 .x21 = s.readReg64 .x21 :=
      (asRet.regs ⟨4, by decide⟩ (by decide)).trans (dsRet.regs ⟨4, by decide⟩ (by decide))
    have b21 : at'.readReg64 .x21 = t.readReg64 .x21 :=
      (atRet.regs ⟨4, by decide⟩ (by decide)).trans (dtRet.regs ⟨4, by decide⟩ (by decide))
    rw [a20, b20, a21, b21, scalar, sIdx, tIdx]
  rw [se, te, dShape, dOtherShape, aShape, aOtherShape, dblEq, addEq,
    doubleDispatch s t here stack, addDispatch ds dt afterDPC afterDSP]
  unfold suffixEvents
  rw [afterASP, scalarEq]

theorem loopTraceEqual {base : Word} {s t a b : State} {n : Nat} {e f}
    (one : LoopTrace base n s a e) (two : LoopTrace base n t b f)
    (stack : s.sp = t.sp) (scalar : s.readReg64 .x20 = t.readReg64 .x20) : e = f := by
  induction one generalizing t b f with
  | done => cases two; rfl
  | @step n s m out first rest i idx step trace tail ih =>
    cases two with
    | @step nOther sOther mOther outOther firstOther restOther j same other publicTrace ending =>
      have eq : i = j := Fin.ext (idx.trans same.symm)
      subst j
      rw [roundTraceEqual trace publicTrace stack scalar,
        ih ending (step.stack.trans (stack.trans other.stack.symm))
          (step.scalar.trans (scalar.trans other.scalar.symm))]

end Crypto.Ed25519.PointMul.ARM64
