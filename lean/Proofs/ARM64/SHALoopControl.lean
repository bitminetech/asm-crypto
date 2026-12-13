import Proofs.ARM64.SHABlockFetch
import Proofs.ARM64.ImportedOuterControl

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (loaded_fetch_of_fetch addWithCarry64_add subtract_one)

theorem loaded_instruction_exact (base : BitVec 64) (s : Arm64.State) (wordIndex : Fin 240)
    (i : Arm64.Instr) (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * wordIndex.val))
    (decoded : Arm64.decode imageWords[wordIndex.val]! = some i)
    (local_ : localInstruction i = true := by rfl) :
    ObservedSteps base s ((program base).evalInst i s) [observe base s i] (isReturn i) := by
  have fetch : (program base).fetch s.pc = some i := by
    rw [pc, image_fetch, decoded]
  have fetched := loaded_fetch_of_fetch loaded fetch
  cases returning : isReturn i
  · exact .step live fetched local_ returning (.done _)
  · exact .ret live fetched local_ returning

theorem loaded_instruction (base : BitVec 64) (s : Arm64.State) (wordIndex : Fin 240)
    (i : Arm64.Instr) (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * wordIndex.val))
    (decoded : Arm64.decode imageWords[wordIndex.val]! = some i)
    (local_ : localInstruction i = true := by rfl) :
    ObservedExecution base s ((program base).evalInst i s) (isReturn i) :=
  ⟨_,loaded_instruction_exact base s wordIndex i loaded live pc decoded local_⟩

theorem loaded_instruction_paired {base : BitVec 64} {s t : Arm64.State} {i : Arm64.Instr}
    (word : Fin 240) (loaded : (program base).CodeLoaded s.mem) (loaded' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * word.val))
    (pc' : t.pc = base + BitVec.ofNat 64 (4 * word.val))
    (decoded : Arm64.decode imageWords[word.val]! = some i) (local_ : localInstruction i = true)
    (sp : s.sp = t.sp)
    (nextPC : ((program base).evalInst i s).pc = ((program base).evalInst i t).pc)
    (nextSP : ((program base).evalInst i s).sp = ((program base).evalInst i t).sp)
    (access : dataAccesses i s = dataAccesses i t) :
    PairedExecution base s t ((program base).evalInst i s) ((program base).evalInst i t) (isReturn i) := by
  have l := loaded_instruction_exact base s word i loaded live pc decoded local_
  have r := loaded_instruction_exact base t word i loaded' live' pc' decoded local_
  rw [← observe_eq_of_public (pc.trans pc'.symm) sp nextPC nextSP access] at r
  exact ⟨_,l,r⟩

private def blockGate : Arm64.Instr := .cbz .W64 false .x3 0x1d8
private def advanceBlock : Arm64.Instr := .addSubImm .W64 .ADD .x2 .x2 64 false
private def decrement : Arm64.Instr := .addSubImm .W64 .SUB .x3 .x3 1 false
private def again : Arm64.Instr := .b (-0x1d4)

private theorem block_gate_eval (base : BitVec 64) (s : Arm64.State) (pc : s.pc = base + 0x90) : (program base).evalInst blockGate s =
      s.setPC (if s.readReg64 .x3 = 0#64 then base + 0x268 else base + 0x94) := by
  change Arm64.execInstWithSvc Arm64.noSyscalls blockGate s = _
  by_cases h : s.readReg64 .x3 = 0#64 <;>
    simp [blockGate, Arm64.execInstWithSvc, Arm64.State.readReg, h, pc, BitVec.add_assoc, Arm64.State.advancePC,
      Arm64.State.setPC]

theorem block_gate_loaded (base : BitVec 64) (s : Arm64.State)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x90) :
    ObservedExecution base s
      (s.setPC (if s.readReg64 .x3 = 0#64 then base + 0x268 else base + 0x94)) := by
  have one := loaded_instruction base s ⟨36, by decide⟩ blockGate code live pc (by decide +kernel)
  have target := block_gate_eval base s pc
  rw [target] at one
  exact one


theorem block_gate_paired {base : BitVec 64} {s t : Arm64.State}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x90) (pc' : t.pc = base + 0x90)
    (sp : s.sp = t.sp) (count : s.readReg64 .x3 = t.readReg64 .x3) :
    let dest := if s.readReg64 .x3 = 0#64 then base + 0x268 else base + 0x94
    PairedExecution base s t (s.setPC dest) (t.setPC dest) := by
  have l := block_gate_eval base s pc
  have r := block_gate_eval base t pc'
  rw [← count] at r
  have pair := loaded_instruction_paired (base := base) (i := blockGate) ⟨36,by decide⟩ code code'
    live live' pc pc' (by decide +kernel) rfl sp
    (by rw [l,r]; rfl) (by rw [l,r]; exact sp) rfl
  rw [l,r] at pair
  exact pair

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
    ObservedExecution base s (advanceState base s) := by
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


theorem advance_paired {base : BitVec 64} {s t : Arm64.State}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x25c) (pc' : t.pc = base + 0x25c) (sp : s.sp = t.sp) :
    PairedExecution base s t (advanceState base s) (advanceState base t) := by
  let a := (s.writeReg64 .x2 (s.readReg64 .x2 + 64)).advancePC
  let a' := (t.writeReg64 .x2 (t.readReg64 .x2 + 64)).advancePC
  let b := (a.writeReg64 .x3 (a.readReg64 .x3 - 1)).advancePC
  let b' := (a'.writeReg64 .x3 (a'.readReg64 .x3 - 1)).advancePC
  have aPC : a.pc = base + 0x260 := by change s.pc + 4 = _; simp [pc,BitVec.add_assoc]
  have aPC' : a'.pc = base + 0x260 := by change t.pc + 4 = _; simp [pc',BitVec.add_assoc]
  have bPC : b.pc = base + 0x264 := by change a.pc + 4 = _; simp [aPC,BitVec.add_assoc]
  have bPC' : b'.pc = base + 0x264 := by change a'.pc + 4 = _; simp [aPC',BitVec.add_assoc]
  have first := loaded_instruction_paired (base := base) (i := advanceBlock) ⟨151,by decide⟩ code code'
    live live' pc pc' (by decide +kernel) rfl sp
    (by rw [advance_eval,advance_eval]; exact aPC.trans aPC'.symm)
    (by rw [advance_eval,advance_eval]; exact sp) rfl
  rw [advance_eval,advance_eval] at first
  have second := loaded_instruction_paired (base := base) (i := decrement) ⟨152,by decide⟩
    (show (program base).CodeLoaded a.mem from code) (show (program base).CodeLoaded a'.mem from code')
    (show a.status = .Running from live) (show a'.status = .Running from live') aPC aPC'
    (by decide +kernel) rfl (show a.sp = a'.sp from sp)
    (by rw [decrement_eval,decrement_eval]; exact bPC.trans bPC'.symm)
    (by rw [decrement_eval,decrement_eval]; exact sp) rfl
  rw [decrement_eval,decrement_eval] at second
  have jump (v : Arm64.State) (atPC : v.pc = base + 0x264) :
      (program base).evalInst again v = v.setPC (base + 0x90) := by
    change Arm64.execInstWithSvc Arm64.noSyscalls again v = _
    simp only [again,Arm64.execInstWithSvc,atPC,BitVec.add_assoc]
    rfl
  have third := loaded_instruction_paired (base := base) (i := again) ⟨153,by decide⟩
    (show (program base).CodeLoaded b.mem from code) (show (program base).CodeLoaded b'.mem from code')
    (show b.status = .Running from live) (show b'.status = .Running from live') bPC bPC'
    (by decide +kernel) rfl (show b.sp = b'.sp from sp)
    (by rw [jump b bPC,jump b' bPC']; rfl) (by rw [jump b bPC,jump b' bPC']; exact sp) rfl
  rw [jump b bPC,jump b' bPC'] at third
  exact first.append (second.append third)


private def phaseGate : Arm64.Instr := .cbz .W64 false .x6 20
private def moveSp : Arm64.Instr := .addSubImm .W64 .ADD .x2 .sp 0 false
private def moveCount : Arm64.Instr := .logicalShift .W64 .ORR .x3 .xzr .x6 .LSL 0
private def zeroPhase : Arm64.Instr := .moveWide .W64 .MOVZ .x6 0 0
private def paddingBack : Arm64.Instr := .b (-0x1e8)

private theorem phase_gate_eval (base : BitVec 64) (s : Arm64.State) (pc : s.pc = base + 0x268) : (program base).evalInst phaseGate s =
      s.setPC (if s.readReg64 .x6 = 0#64 then base + 0x27c else base + 0x26c) := by
  change Arm64.execInstWithSvc Arm64.noSyscalls phaseGate s = _
  by_cases h : s.readReg64 .x6 = 0#64 <;>
    simp [phaseGate, Arm64.execInstWithSvc, Arm64.State.readReg, h, pc, BitVec.add_assoc, Arm64.State.advancePC,
      Arm64.State.setPC]

theorem phase_gate_loaded (base : BitVec 64) (s : Arm64.State)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x268) :
    ObservedExecution base s
      (s.setPC (if s.readReg64 .x6 = 0#64 then base + 0x27c else base + 0x26c)) := by
  have one := loaded_instruction base s ⟨154, by decide⟩ phaseGate code live pc (by decide +kernel)
  have target := phase_gate_eval base s pc
  rw [target] at one
  exact one

theorem phase_gate_paired {base : BitVec 64} {s t : Arm64.State}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x268) (pc' : t.pc = base + 0x268)
    (sp : s.sp = t.sp) (count : s.readReg64 .x6 = t.readReg64 .x6) :
    let dest := if s.readReg64 .x6 = 0#64 then base + 0x27c else base + 0x26c
    PairedExecution base s t (s.setPC dest) (t.setPC dest) := by
  have l := phase_gate_eval base s pc
  have r := phase_gate_eval base t pc'
  rw [← count] at r
  have pair := loaded_instruction_paired (base := base) (i := phaseGate) ⟨154,by decide⟩ code code'
    live live' pc pc' (by decide +kernel) rfl sp
    (by rw [l,r]; rfl) (by rw [l,r]; exact sp) rfl
  rw [l,r] at pair
  exact pair


def paddingState (base : BitVec 64) (s : Arm64.State) : Arm64.State :=
  (((s.writeReg64 .x2 s.sp).writeReg64 .x3 (s.readReg64 .x6)).writeReg64 .x6 0).setPC (base + 0x90)

set_option maxRecDepth 8192 in
theorem padding_phase_loaded (base : BitVec 64) (s : Arm64.State)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x268)
    (nonzero : s.readReg64 .x6 ≠ 0#64) :
    ObservedExecution base s (paddingState base s) := by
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


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem padding_phase_paired {base : BitVec 64} {s t : Arm64.State}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x268) (pc' : t.pc = base + 0x268)
    (sp : s.sp = t.sp) (count : s.readReg64 .x6 = t.readReg64 .x6)
    (nonzero : s.readReg64 .x6 ≠ 0#64) :
    PairedExecution base s t (paddingState base s) (paddingState base t) := by
  let a := s.setPC (base + 0x26c)
  let b := (a.writeReg64 .x2 s.sp).advancePC
  let c := (b.writeReg64 .x3 (s.readReg64 .x6)).advancePC
  let d := (c.writeReg64 .x6 0).advancePC
  let a' := t.setPC (base + 0x26c)
  let b' := (a'.writeReg64 .x2 t.sp).advancePC
  let c' := (b'.writeReg64 .x3 (t.readReg64 .x6)).advancePC
  let d' := (c'.writeReg64 .x6 0).advancePC
  have gate := phase_gate_paired code code' live live' pc pc' sp count
  rw [if_neg nonzero] at gate
  have aEval : (program base).evalInst moveSp a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls moveSp a = _
    simp [moveSp, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add, a, b, Arm64.State.setPC]
  have aEval' : (program base).evalInst moveSp a' = b' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls moveSp a' = _
    simp [moveSp, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add, a', b', Arm64.State.setPC]
  have aRun := loaded_instruction_paired (base := base) (i := moveSp) ⟨155,by decide⟩
    (show (program base).CodeLoaded a.mem from code) (show (program base).CodeLoaded a'.mem from code')
    (show a.status = .Running from live) (show a'.status = .Running from live') rfl rfl
    (by decide +kernel) rfl (show a.sp = a'.sp from sp)
    (by rw [aEval,aEval']; change base + 0x26c + 4 = base + 0x26c + 4; rfl) (by rw [aEval,aEval']; exact sp) rfl
  rw [aEval,aEval'] at aRun
  have bPc : b.pc = base + 0x270 := by change base + 0x26c + 4 = _; simp [BitVec.add_assoc]
  have bPc' : b'.pc = base + 0x270 := by change base + 0x26c + 4 = _; simp [BitVec.add_assoc]
  have bEval : (program base).evalInst moveCount b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls moveCount b = _
    simp [moveCount, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, a, b, c, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  have bEval' : (program base).evalInst moveCount b' = c' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls moveCount b' = _
    simp [moveCount, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, a', b', c', Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  have bRun := loaded_instruction_paired (base := base) (i := moveCount) ⟨156,by decide⟩
    (show (program base).CodeLoaded b.mem from code) (show (program base).CodeLoaded b'.mem from code')
    (show b.status = .Running from live) (show b'.status = .Running from live') bPc bPc'
    (by decide +kernel) rfl (show b.sp = b'.sp from sp)
    (by rw [bEval,bEval']; change b.pc + 4 = b'.pc + 4; rw [bPc,bPc']) (by rw [bEval,bEval']; exact sp) rfl
  rw [bEval,bEval'] at bRun
  have cPc : c.pc = base + 0x274 := by change b.pc + 4 = _; simp [bPc, BitVec.add_assoc]
  have cPc' : c'.pc = base + 0x274 := by change b'.pc + 4 = _; simp [bPc', BitVec.add_assoc]
  have cEval : (program base).evalInst zeroPhase c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls zeroPhase c = _
    simp [zeroPhase, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg, d]
  have cEval' : (program base).evalInst zeroPhase c' = d' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls zeroPhase c' = _
    simp [zeroPhase, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg, d']
  have cRun := loaded_instruction_paired (base := base) (i := zeroPhase) ⟨157,by decide⟩
    (show (program base).CodeLoaded c.mem from code) (show (program base).CodeLoaded c'.mem from code')
    (show c.status = .Running from live) (show c'.status = .Running from live') cPc cPc'
    (by decide +kernel) rfl (show c.sp = c'.sp from sp)
    (by rw [cEval,cEval']; change c.pc + 4 = c'.pc + 4; rw [cPc,cPc']) (by rw [cEval,cEval']; exact sp) rfl
  rw [cEval,cEval'] at cRun
  have dPc : d.pc = base + 0x278 := by change c.pc + 4 = _; simp [cPc, BitVec.add_assoc]
  have dPc' : d'.pc = base + 0x278 := by change c'.pc + 4 = _; simp [cPc', BitVec.add_assoc]
  have finish : (program base).evalInst paddingBack d = paddingState base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls paddingBack d = _
    simp only [paddingBack, Arm64.execInstWithSvc, dPc, BitVec.add_assoc]
    rfl
  have finish' : (program base).evalInst paddingBack d' = paddingState base t := by
    change Arm64.execInstWithSvc Arm64.noSyscalls paddingBack d' = _
    simp only [paddingBack, Arm64.execInstWithSvc, dPc', BitVec.add_assoc]
    rfl
  have dRun := loaded_instruction_paired (base := base) (i := paddingBack) ⟨158,by decide⟩
    (show (program base).CodeLoaded d.mem from code) (show (program base).CodeLoaded d'.mem from code')
    (show d.status = .Running from live) (show d'.status = .Running from live') dPc dPc'
    (by decide +kernel) rfl (show d.sp = d'.sp from sp)
    (by rw [finish,finish']; rfl) (by rw [finish,finish']; exact sp) rfl
  rw [finish,finish'] at dRun
  exact gate.append (aRun.append (bRun.append (cRun.append dRun)))

end Crypto.ARM64.SHA
