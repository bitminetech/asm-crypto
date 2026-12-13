import Proofs.ARM64.SHABlockFetch
import Proofs.ARM64.ImportedOuterControl

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (loaded_fetch_of_fetch addWithCarry64_add subtract_one)

theorem chain {prog : Arm64.Program} {s mid out : Arm64.State}
    (first : Arm64.Steps prog s mid) (last : Arm64.Steps prog mid out) :
    Arm64.Steps prog s out := by
  induction first with
  | refl => exact last
  | step step _ ih => exact .step step (ih last)

theorem loaded_instruction (base : BitVec 64) (s : Arm64.State) (wordIndex : Fin 240)
    (i : Arm64.Instr) (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * wordIndex.val))
    (decoded : Arm64.decode imageWords[wordIndex.val]! = some i) :
    Arm64.Steps (program base) s ((program base).evalInst i s) := by
  have fetch : (program base).fetch s.pc = some i := by
    rw [pc, image_fetch, decoded]
  exact .step (.exec live (loaded_fetch_of_fetch loaded fetch)) (.refl _)

private def blockGate : Arm64.Instr := .cbz .W64 false .x3 0x1d8
private def advanceBlock : Arm64.Instr := .addSubImm .W64 .ADD .x2 .x2 64 false
private def decrement : Arm64.Instr := .addSubImm .W64 .SUB .x3 .x3 1 false
private def again : Arm64.Instr := .b (-0x1d4)

theorem block_gate_loaded (base : BitVec 64) (s : Arm64.State)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x90) :
    Arm64.Steps (program base) s
      (s.setPC (if s.readReg64 .x3 = 0#64 then base + 0x268 else base + 0x94)) := by
  have one := loaded_instruction base s ⟨36, by decide⟩ blockGate code live pc (by decide +kernel)
  have target : (program base).evalInst blockGate s =
      s.setPC (if s.readReg64 .x3 = 0#64 then base + 0x268 else base + 0x94) := by
    change Arm64.execInstWithSvc Arm64.noSyscalls blockGate s = _
    by_cases h : s.readReg64 .x3 = 0#64 <;>
      simp [blockGate, Arm64.execInstWithSvc, Arm64.State.readReg, h, pc, BitVec.add_assoc, Arm64.State.advancePC,
        Arm64.State.setPC]
  rw [target] at one
  exact one

private theorem advance_eval (base : BitVec 64) (s : Arm64.State) :
    (program base).evalInst advanceBlock s = (s.writeReg64 .x2 (s.readReg64 .x2 + 64)).advancePC := by
  change Arm64.execInstWithSvc Arm64.noSyscalls advanceBlock s = _
  simp [advanceBlock, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]

private theorem decrement_eval (base : BitVec 64) (s : Arm64.State) :
    (program base).evalInst decrement s = (s.writeReg64 .x3 (s.readReg64 .x3 - 1)).advancePC := by
  change Arm64.execInstWithSvc Arm64.noSyscalls decrement s = _
  simp [decrement, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, subtract_one]

def advanceState (base : BitVec 64) (s : Arm64.State) : Arm64.State :=
  ((s.writeReg64 .x2 (s.readReg64 .x2 + 64)).writeReg64 .x3 (s.readReg64 .x3 - 1)).setPC (base + 0x90)

/-- ADD, SUB and the direct back-edge advance exactly one loaded block. -/
theorem advance_loaded (base : BitVec 64) (s : Arm64.State)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x25c) :
    Arm64.Steps (program base) s (advanceState base s) := by
  let a := (s.writeReg64 .x2 (s.readReg64 .x2 + 64)).advancePC
  let b := (a.writeReg64 .x3 (a.readReg64 .x3 - 1)).advancePC
  have aRun := loaded_instruction base s ⟨151, by decide⟩ advanceBlock code live pc (by decide +kernel)
  rw [show (program base).evalInst advanceBlock s = a from advance_eval base s] at aRun
  have ap : a.pc = base + 0x260 := by
    change s.pc + 4 = _
    simp [pc, BitVec.add_assoc]
  have bRun := loaded_instruction base a ⟨152, by decide⟩ decrement code live ap (by decide +kernel)
  rw [show (program base).evalInst decrement a = b from decrement_eval base a] at bRun
  have bp : b.pc = base + 0x264 := by
    change a.pc + 4 = _
    simp [ap, BitVec.add_assoc]
  have back := loaded_instruction base b ⟨153, by decide⟩ again code live bp (by decide +kernel)
  have next : (program base).evalInst again b = advanceState base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls again b = _
    simp only [again, Arm64.execInstWithSvc, bp, BitVec.add_assoc]
    rfl
  rw [next] at back
  exact chain aRun (chain bRun back)


private def phaseGate : Arm64.Instr := .cbz .W64 false .x6 20
private def moveSp : Arm64.Instr := .addSubImm .W64 .ADD .x2 .sp 0 false
private def moveCount : Arm64.Instr := .logicalShift .W64 .ORR .x3 .xzr .x6 .LSL 0
private def zeroPhase : Arm64.Instr := .moveWide .W64 .MOVZ .x6 0 0
private def paddingBack : Arm64.Instr := .b (-0x1e8)

theorem phase_gate_loaded (base : BitVec 64) (s : Arm64.State)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x268) :
    Arm64.Steps (program base) s
      (s.setPC (if s.readReg64 .x6 = 0#64 then base + 0x27c else base + 0x26c)) := by
  have one := loaded_instruction base s ⟨154, by decide⟩ phaseGate code live pc (by decide +kernel)
  have target : (program base).evalInst phaseGate s =
      s.setPC (if s.readReg64 .x6 = 0#64 then base + 0x27c else base + 0x26c) := by
    change Arm64.execInstWithSvc Arm64.noSyscalls phaseGate s = _
    by_cases h : s.readReg64 .x6 = 0#64 <;>
      simp [phaseGate, Arm64.execInstWithSvc, Arm64.State.readReg, h, pc, BitVec.add_assoc, Arm64.State.advancePC,
        Arm64.State.setPC]
  rw [target] at one
  exact one

def paddingState (base : BitVec 64) (s : Arm64.State) : Arm64.State :=
  (((s.writeReg64 .x2 s.sp).writeReg64 .x3 (s.readReg64 .x6)).writeReg64 .x6 0).setPC (base + 0x90)

set_option maxRecDepth 8192 in
theorem padding_phase_loaded (base : BitVec 64) (s : Arm64.State)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x268)
    (nonzero : s.readReg64 .x6 ≠ 0#64) :
    Arm64.Steps (program base) s (paddingState base s) := by
  let a := s.setPC (base + 0x26c)
  let b := (a.writeReg64 .x2 s.sp).advancePC
  let c := (b.writeReg64 .x3 (s.readReg64 .x6)).advancePC
  let d := (c.writeReg64 .x6 0).advancePC
  have gate := phase_gate_loaded base s code live pc
  rw [if_neg nonzero] at gate
  have aRun := loaded_instruction base a ⟨155, by decide⟩ moveSp code live rfl (by decide +kernel)
  have aEval : (program base).evalInst moveSp a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls moveSp a = _
    simp [moveSp, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add, a, b, Arm64.State.setPC]
  rw [aEval] at aRun
  have bPc : b.pc = base + 0x270 := by change base + 0x26c + 4 = _; simp [BitVec.add_assoc]
  have bRun := loaded_instruction base b ⟨156, by decide⟩ moveCount code live bPc (by decide +kernel)
  have bEval : (program base).evalInst moveCount b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls moveCount b = _
    simp [moveCount, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, a, b, c, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  rw [bEval] at bRun
  have cPc : c.pc = base + 0x274 := by change b.pc + 4 = _; simp [bPc, BitVec.add_assoc]
  have cRun := loaded_instruction base c ⟨157, by decide⟩ zeroPhase code live cPc (by decide +kernel)
  have cEval : (program base).evalInst zeroPhase c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls zeroPhase c = _
    simp [zeroPhase, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg, d]
  rw [cEval] at cRun
  have dPc : d.pc = base + 0x278 := by change c.pc + 4 = _; simp [cPc, BitVec.add_assoc]
  have back := loaded_instruction base d ⟨158, by decide⟩ paddingBack code live dPc (by decide +kernel)
  have finish : (program base).evalInst paddingBack d = paddingState base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls paddingBack d = _
    simp only [paddingBack, Arm64.execInstWithSvc, dPc, BitVec.add_assoc]
    rfl
  rw [finish] at back
  exact chain gate (chain aRun (chain bRun (chain cRun back)))

end Crypto.ARM64.SHA
