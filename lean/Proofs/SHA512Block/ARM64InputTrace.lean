import Proofs.SHA512Block.ARM64BlockReplay
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canWrite writeWords_canRead)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted checkStraightLine run_append)
open Crypto.Reference.SHA512Block (Word)


private def wordLoadEvents (pc sp src dst : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 8⟩]⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, dst, 8⟩]⟩]

private theorem loadWord_observed (s : Arm64.State)
    (r : s.mem.canRead (s.readReg64 .x1) 8 = true) (w : s.mem.canWrite (s.readReg64 .x4) 8 = true) :
    decodedEvents loadWordCode s = wordLoadEvents s.pc s.sp (s.readReg64 .x1) (s.readReg64 .x4) := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at r w
  simp (config := {decide := true}) [decodedEvents, wordLoadEvents, loadWordCode, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execDataProc1, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
    r, w, BitVec.add_assoc]

private theorem loadWordLatch_observed (s : Arm64.State) :
    decodedEvents loadWordLatch s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + (if s.readReg64 .x15 = 1#64 then 8#64 else -12#64), s.sp, s.sp, []⟩] := by
  let op : Arm64.Instr := .addSubImm .W64 .SUBS .x15 .x15 1#12 false
  let mid := Arm64.execInstWithSvc Arm64.noSyscalls op s
  let out := runDecoded loadWordLatch s
  change ([⟨s.pc, mid.pc, s.sp, mid.sp, []⟩, ⟨mid.pc, out.pc, mid.sp, out.sp, []⟩] : List InstructionObservation) = _
  have step := loadWordLatch_effect s
  rw [show mid.pc = s.pc + 4#64 from rfl, show mid.sp = s.sp from rfl,
    show out.pc = _ from step.2.1, show out.sp = _ from step.2.2.2.2.stack]

private theorem loadStep_observed {s t : Arm64.State}
    (a : s.mem.canRead (s.readReg64 .x1) 8 = true) (b : t.mem.canRead (t.readReg64 .x1) 8 = true)
    (c : s.mem.canWrite (s.readReg64 .x4) 8 = true) (d : t.mem.canWrite (t.readReg64 .x4) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (dst : s.readReg64 .x4 = t.readReg64 .x4) (count : s.readReg64 .x15 = t.readReg64 .x15) :
    decodedEvents (loadWordCode ++ loadWordLatch) s = decodedEvents (loadWordCode ++ loadWordLatch) t := by
  have left := loadWord_effect s a c
  have right := loadWord_effect t b d
  have site := left.pc.trans ((congrArg (· + 12#64) pc).trans right.pc.symm)
  have st := left.sp.trans (sp.trans right.sp.symm)
  have ctr := left.count.trans (count.trans right.count.symm)
  rw [decodedEvents_append, decodedEvents_append, loadWord_observed s a c, loadWord_observed t b d,
    loadWordLatch_observed, loadWordLatch_observed, site, st, ctr, pc, sp, src, dst]

private theorem loadWordGrant (s : Arm64.State) (a : LoadInputGrant s) (i : Fin 16) :
    let mid := loadInputRun s i.val
    mid.mem.canRead (mid.readReg64 .x1) 8 = true ∧ mid.mem.canWrite (mid.readReg64 .x4) 8 = true := by
  dsimp only
  have view := loadInputRun_effect s a i.val (by have := i.isLt; omega)
  constructor
  · rw [view.source, view.memory]
    exact writeWords_canRead _ _ _ _ _ _ (a.source i)
  · rw [view.target, view.memory, writeWords_canWrite]
    exact a.target i

def loadInputCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => loadInputCode n ++ (loadWordCode ++ loadWordLatch)

theorem loadInputCode_local (n : Nat) : (loadInputCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have forms : (loadWordCode ++ loadWordLatch).all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [loadInputCode, ih, forms]

set_option maxRecDepth 8192 in
theorem loadInput_tracePublic {base : Word} {s t : Arm64.State}
    (a : LoadInputGrant s) (b : LoadInputGrant t)
    (leftPC : s.pc = base + 16#64) (rightPC : t.pc = base + 16#64)
    (leftText : (blockProgram base).CodeLoaded s.mem) (rightText : (blockProgram base).CodeLoaded t.mem)
    (leftLive : s.status = .Running) (rightLive : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1) (dst : s.readReg64 .x4 = t.readReg64 .x4) :
    ∀ n ≤ 16, ∃ events,
      Replay (blockProgram base) s (loadInputCode n) events (loadInputRun s n) ∧
      Replay (blockProgram base) t (loadInputCode n) events (loadInputRun t n) := by
  intro n fit
  induction n with
  | zero => exact ⟨[], .nil _ leftLive, .nil _ rightLive⟩
  | succ n ih =>
    let j : Fin 16 := ⟨n, by omega⟩
    let s' := loadInputRun s n
    let t' := loadInputRun t n
    obtain ⟨prefixEvents, x, y⟩ := ih (by omega)
    have px := loadInputRun_effect s a n (by omega)
    have py := loadInputRun_effect t b n (by omega)
    have siteS : s'.pc = base + 16#64 := by
      rw [show s'.pc = _ from px.pc, if_neg (by omega), BitVec.add_zero, leftPC]
    have siteT : t'.pc = base + 16#64 := by
      rw [show t'.pc = _ from py.pc, if_neg (by omega), BitVec.add_zero, rightPC]
    have sx := loadInputRun_effect s a (n + 1) fit
    have sy := loadInputRun_effect t b (n + 1) fit
    have checked : checkStraightLine blockProgram 16 (loadWordCode ++ loadWordLatch) = true := by decide +kernel
    have aliveS : (runDecoded (loadWordCode ++ loadWordLatch) s').status = .Running := by
      rw [run_append]
      exact sx.status.trans leftLive
    have aliveT : (runDecoded (loadWordCode ++ loadWordLatch) t').status = .Running := by
      rw [run_append]
      exact sy.status.trans rightLive
    obtain ⟨_, stageS⟩ := fragment_replay checked siteS (x.keeps_code (loadInputCode_local n) leftText) aliveS
    obtain ⟨_, stageT⟩ := fragment_replay checked siteT (y.keeps_code (loadInputCode_local n) rightText) aliveT
    have ra := loadWordGrant s a j
    have rb := loadWordGrant t b j
    have observed := loadStep_observed ra.1 rb.1 ra.2 rb.2 (siteS.trans siteT.symm)
      (px.stack.trans (sp.trans py.stack.symm))
      (px.source.trans ((congrArg (· + Crypto.SHA512Block.RISCV64.wordOffset n) src).trans py.source.symm))
      (px.target.trans ((congrArg (· + Crypto.SHA512Block.RISCV64.wordOffset n) dst).trans py.target.symm))
      (px.count.trans py.count.symm)
    have same := stageS.decoded_events.trans (observed.trans stageT.decoded_events.symm)
    rw [run_append] at stageS stageT
    exact ⟨_, x.append stageS, y.append (same.symm ▸ stageT)⟩

end Crypto.SHA512Block.ARM64
