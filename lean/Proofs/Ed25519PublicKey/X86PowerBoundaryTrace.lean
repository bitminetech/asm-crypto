import Proofs.SHA512Block.X86SeedCopyPublicTrace
import Proofs.SHA512Block.X86BlockPublicReplay
import Proofs.Ed25519PublicKey.X86PowerLoopPublicTrace
import Proofs.Ed25519PublicKey.X86PointSnapshotTrace
import Proofs.Ed25519PublicKey.X86SharedRegisterTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation seedReplay_matched)
open Crypto.X25519.Add (FieldElement)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

def powerPointers : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩]

def powerInit : List Instr :=
  [⟨.mov .q (atBase .rsp 32) (.imm 1#64), 9⟩, ⟨.mov .q (atBase .rsp 40) (.imm 0#64), 9⟩,
    ⟨.mov .q (atBase .rsp 48) (.imm 0#64), 9⟩, ⟨.mov .q (atBase .rsp 56) (.imm 0#64), 9⟩,
    ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩]

theorem setupSplit : powerSetup = powerPointers ++ snapshotWords .rdi 0 4 ++ powerInit := rfl

private theorem observation_append (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, blockObservation, ih, List.foldl_cons, run]

private theorem run_append (a b : List Instr) (s : Cpu) :
    run (a ++ b) s = run b (run a s) := List.foldl_append

set_option maxHeartbeats 1500000 in
theorem powerPointers_view (s : Cpu) (live : s.ms = none) :
    let out := run powerPointers s
    out.rip = s.rip + 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.ms = none := by
  let i : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩
  let j : Instr := ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
  have first : step i s = {s with regs := s.regs.set .rbx (s.regs.get .rdx), rip := s.rip + 3#64} := by
    simp [i, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have second (u : Cpu) (awake : u.ms = none) :
      step j u = {u with regs := u.regs.set .r13 (u.regs.get .rsi), rip := u.rip + 3#64} := by
    simp [j, step, Cpu.stopped, awake, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have after : (step i s).ms = none := (congrArg Cpu.ms first).trans live
  change (step j (step i s)).rip = _ ∧ (step j (step i s)).regs.get .rsp = _ ∧
    (step j (step i s)).regs.get .rdi = _ ∧ (step j (step i s)).ms = _
  rw [second _ after, first]
  simp (config := {decide := true}) [Regs.get_set_ne, live, BitVec.add_assoc]

def initEvents (pc sp : Val) : List Event :=
  [(pc, powerInit[0]!, [⟨true, sp + 32#64, 8⟩]), (pc + 9#64, powerInit[1]!, [⟨true, sp + 40#64, 8⟩]),
    (pc + 18#64, powerInit[2]!, [⟨true, sp + 48#64, 8⟩]), (pc + 27#64, powerInit[3]!, [⟨true, sp + 56#64, 8⟩]),
    (pc + 36#64, powerInit[4]!, [])]

set_option maxRecDepth 8192 in
theorem powerInit_observed (s : Cpu) (live : s.ms = none) :
    blockObservation powerInit s = initEvents s.rip (s.regs.get .rsp) := by
  simp (config := {decide := true}) [powerInit, atBase, blockObservation, initEvents,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Ea.addr, Ea.offset, BitVec.add_assoc]

private def outputEvents (pc sp dst : Val) : List Event :=
  [(pc, powerOutputCode[0]!, [⟨false, sp + 32#64, 8⟩]), (pc + 5#64, powerOutputCode[1]!, [⟨true, dst, 8⟩]),
    (pc + 8#64, powerOutputCode[2]!, [⟨false, sp + 40#64, 8⟩]), (pc + 13#64, powerOutputCode[3]!, [⟨true, dst + 8#64, 8⟩]),
    (pc + 17#64, powerOutputCode[4]!, [⟨false, sp + 48#64, 8⟩]),
    (pc + 22#64, powerOutputCode[5]!, [⟨true, dst + 16#64, 8⟩]),
    (pc + 26#64, powerOutputCode[6]!, [⟨false, sp + 56#64, 8⟩]),
    (pc + 31#64, powerOutputCode[7]!, [⟨true, dst + 24#64, 8⟩])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerOutput_observed (s : Cpu) (live : s.ms = none) :
    blockObservation powerOutputCode s = outputEvents s.rip (s.regs.get .rsp) (s.regs.get .rbx) := by
  have shape : powerOutputCode =
      [⟨.mov .q (.reg .rax) (atBase .rsp 32), 5⟩, ⟨.mov .q (atBase .rbx 0) (.reg .rax), 3⟩,
        ⟨.mov .q (.reg .rax) (atBase .rsp 40), 5⟩, ⟨.mov .q (atBase .rbx 8) (.reg .rax), 4⟩,
        ⟨.mov .q (.reg .rax) (atBase .rsp 48), 5⟩, ⟨.mov .q (atBase .rbx 16) (.reg .rax), 4⟩,
        ⟨.mov .q (.reg .rax) (atBase .rsp 56), 5⟩, ⟨.mov .q (atBase .rbx 24) (.reg .rax), 4⟩] := rfl
  simp (config := {decide := true}) [shape, outputEvents, blockObservation, atBase, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]

structure PowerCallerPublicMatch (base : Val) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  savedPC : (powerSaved s).rip = (powerSaved t).rip
  savedSP : (powerSaved s).regs.get .rsp = (powerSaved t).regs.get .rsp
  input : (powerSaved s).regs.get .rdi = (powerSaved t).regs.get .rdi
  loop : ∀ i : Fin 255, PowerRoundPublicMatch (powerPrefix base s i.val) (powerPrefix base t i.val)
  outputPC : (powerFinished base s).rip = (powerFinished base t).rip
  outputSP : (powerFinished base s).regs.get .rsp = (powerFinished base t).regs.get .rsp
  outputAddr : (powerFinished base s).regs.get .rbx = (powerFinished base t).regs.get .rbx
  restoredPC : (powerOutput base s).rip = (powerOutput base t).rip
  restoredSP : (powerOutput base s).regs.get .rsp = (powerOutput base t).regs.get .rsp

private theorem setup_observed {base s t}
    (same : PowerCallerPublicMatch base s t) (ls : (powerSaved s).ms = none) (lt : (powerSaved t).ms = none) :
    blockObservation powerSetup (powerSaved s) = blockObservation powerSetup (powerSaved t) := by
  have reg : blockObservation powerPointers (powerSaved s) = blockObservation powerPointers (powerSaved t) :=
    twoRegisterMoves_observed .rbx .rdx .r13 .rsi ls lt same.savedPC
  have vs := powerPointers_view (powerSaved s) ls
  have vt := powerPointers_view (powerSaved t) lt
  have pc := vs.1.trans ((congrArg (· + 6#64) same.savedPC).trans vt.1.symm)
  have sp := vs.2.1.trans (same.savedSP.trans vt.2.1.symm)
  have src := vs.2.2.1.trans (same.input.trans vt.2.2.1.symm)
  obtain ⟨observed, line, stackS, stackT, _, _, _, _, liveS, liveT⟩ :=
    snapshotWords_tracePublic .rdi 0 (by decide) pc sp src vs.2.2.2 vt.2.2.2 4
  have snap : blockObservation (snapshotWords .rdi 0 4) (run powerPointers (powerSaved s)) =
      blockObservation (snapshotWords .rdi 0 4) (run powerPointers (powerSaved t)) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact observed
  simp only [setupSplit, observation_append]
  rw [reg, snap, run_append, run_append, powerInit_observed _ liveS, powerInit_observed _ liveT, line, stackS, stackT, sp]

private theorem access_live {base auth s i tail} (p : PowerAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

private theorem nativeRestore_tracePublic {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    blockObservation powerNativeRestore s = blockObservation powerNativeRestore t := by
  have ss := powerStatus_frame s liveS
  have st := powerStatus_frame t liveT
  have tail : blockObservation powerRestore (powerStatusReady s) =
      blockObservation powerRestore (powerStatusReady t) := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerReturn_tracePublic 72 4
      (ss.2.2.1.trans ((congrArg (· + 2#64) pc).trans st.2.2.1.symm))
      (ss.2.1.trans (sp.trans st.2.1.symm)) ss.2.2.2 st.2.2.2
  change (s.rip, powerStatus, []) :: blockObservation powerRestore (powerStatusReady s) =
    (t.rip, powerStatus, []) :: blockObservation powerRestore (powerStatusReady t)
  exact congrArg₂ List.cons (congrArg (fun x => (x, powerStatus, [])) pc) tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem power_linkedTracePublic_count {windows base a b s t} {inputS inputT : FieldElement}
    (ps : PowerPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerPlacement (imageBase windows base .fieldPower) b t)
    (ms : PowerMathPlacement (imageBase windows base .fieldPower) s inputS)
    (mt : PowerMathPlacement (imageBase windows base .fieldPower) t inputT)
    (same : PowerCallerPublicMatch (imageBase windows base .fieldPower) s t) :
    ∃ events, LinkedReplay windows base a s events (powerReturned (imageBase windows base .fieldPower) s) ∧
      LinkedReplay windows base b t events (powerReturned (imageBase windows base .fieldPower) t) ∧ events.length ≤ 255 * 8256 + 128 := by
  have entry : blockObservation powerSave s = blockObservation powerSave t := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 72 4 same.pc same.sp (access_live ps.save) (access_live pt.save)
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched ps.save pt.save entry
  obtain ⟨_, setupS, setupT⟩ := seedReplay_matched ps.setup pt.setup
    (setup_observed same (access_live ps.setup) (access_live pt.setup))
  obtain ⟨_, loopS, loopT, loopCount⟩ := powerPrefix_linkedTracePublic_count ps pt ms mt same.loop 255 (by decide)
  have output : blockObservation powerOutputCode (powerFinished (imageBase windows base .fieldPower) s) =
      blockObservation powerOutputCode (powerFinished (imageBase windows base .fieldPower) t) := by
    rw [powerOutput_observed _ (access_live ps.output), powerOutput_observed _ (access_live pt.output),
      same.outputPC, same.outputSP, same.outputAddr]
  obtain ⟨_, emitS, emitT⟩ := seedReplay_matched ps.output pt.output output
  have restore := nativeRestore_tracePublic same.restoredPC same.restoredSP
    (access_live ps.restore) (access_live pt.restore)
  obtain ⟨_, retS, retT⟩ := seedReplay_matched ps.restore pt.restore restore
  have attach {auth state out code es} (p : Crypto.SHA512Block.X86_64.MachineSeedReplay pointDecode powerImage
      (imageBase windows base .fieldPower) auth state code es out) : LinkedReplay windows base auth state es out :=
    LinkedReplay.fromScalar (routine := .fieldPower) (fun _ => rfl) p
  refine ⟨_, ((((attach saveS).append (attach setupS)).append loopS).append (attach emitS)).append (attach retS),
    ((((attach saveT).append (attach setupT)).append loopT).append (attach emitT)).append (attach retT), ?_⟩
  have budget : powerSave.length + powerSetup.length + powerOutputCode.length + powerNativeRestore.length ≤ 128 := by
    decide +kernel
  simp only [List.length_append, saveS.event_count, setupS.event_count, emitS.event_count, retS.event_count]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem power_linkedTracePublic {windows base a b s t} {inputS inputT : FieldElement}
    (ps : PowerPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerPlacement (imageBase windows base .fieldPower) b t)
    (ms : PowerMathPlacement (imageBase windows base .fieldPower) s inputS)
    (mt : PowerMathPlacement (imageBase windows base .fieldPower) t inputT)
    (same : PowerCallerPublicMatch (imageBase windows base .fieldPower) s t) :
    ∃ events, LinkedReplay windows base a s events (powerReturned (imageBase windows base .fieldPower) s) ∧
      LinkedReplay windows base b t events (powerReturned (imageBase windows base .fieldPower) t) := by
  obtain ⟨ev, ps', pt', _⟩ := power_linkedTracePublic_count ps pt ms mt same
  exact ⟨ev, ps', pt'⟩

end Crypto.Ed25519.PublicKey.X86_64
