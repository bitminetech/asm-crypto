import Proofs.Ed25519PublicKey.X86PointMaskTrace
import Proofs.Ed25519PublicKey.X86PointCoreTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.SHA512Block.X86_64 (MachineSeedCallView seedCall seedCallAccess)

def mulSetupCode (op : PointOperation) : List Instr :=
  match op with
  | .doubling => mulDoubleArgs
  | .addition => mulAddArgs

def mulSetupDisplacement (op : PointOperation) : Val :=
  match op with
  | .doubling => doubleDisplacement
  | .addition => addDisplacement

def pointRoundArgsAddress (op : PointOperation) (s : Cpu) : Val :=
  s.regs.get .rsp + match op with
  | .doubling => 0#64
  | .addition => 128#64

structure PointRoundArgumentView (op : PointOperation) (s ready : Cpu) : Prop where
  pc : ready.rip = s.rip + (match op with | .addition => 19#64 | .doubling => 6#64)
  stack : ready.regs.get .rsp = s.regs.get .rsp
  output : ready.regs.get .rdi = pointRoundArgsAddress op s
  left : ready.regs.get .rsi = s.regs.get .rsp
  right : op = .addition → ready.regs.get .rdx = s.regs.get .rsp + 256#64

private theorem pointDoubleSetup (s : Cpu) (running : s.ms = none) :
    let first := step (move .rdi .rsp) s
    first.rip = s.rip + 3#64 ∧ first.ms = none ∧
      PointRoundArgumentView .doubling s (run mulDoubleArgs s) := by
  let first := step (move .rdi .rsp) s
  have effect := move_effect s .rdi .rsp running
  have ready : first.ms = none := (congrArg Cpu.ms effect).trans running
  have pc : first.rip = s.rip + 3#64 := congrArg Cpu.rip effect
  have next := move_effect first .rsi .rsp ready
  refine ⟨pc, ready, ?_⟩
  change PointRoundArgumentView .doubling s (step (move .rsi .rsp) first)
  rw [next, show first = _ from effect]
  constructor <;> simp (config := {decide := true}) [pointRoundArgsAddress, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem pointAddSetup (s : Cpu) (running : s.ms = none) :
    let first := step mulAddArgs[0]! s
    let next := step (move .rsi .rsp) first
    first.rip = s.rip + 8#64 ∧ next.rip = s.rip + 11#64 ∧ PointRoundArgumentView .addition s (run mulAddArgs s) := by
  let first := step mulAddArgs[0]! s
  let next := step (move .rsi .rsp) first
  have a : first = {s with regs := s.regs.set .rdi (s.regs.get .rsp + 128#64), rip := s.rip + 8#64} := by
    change step ⟨.lea .q .rdi {base := some .rsp, disp := 128#64}, 8⟩ s = _
    rw [step_lea _ _ _ running rfl]
    simp [Ea.offset, Value.writeView_q]
  have aLive : first.ms = none := (congrArg Cpu.ms a).trans running
  have b := move_effect first .rsi .rsp aLive
  have bLive : next.ms = none := (congrArg Cpu.ms b).trans aLive
  have c : step mulAddArgs[2]! next =
      {next with regs := next.regs.set .rdx (next.regs.get .rsp + 256#64), rip := next.rip + 8#64} := by
    change step ⟨.lea .q .rdx {base := some .rsp, disp := 256#64}, 8⟩ next = _
    rw [step_lea _ _ _ bLive rfl]
    simp [Ea.offset, Value.writeView_q]
  refine ⟨congrArg Cpu.rip a, ?_, ?_⟩
  · rw [show next.rip = _ from congrArg Cpu.rip b, show first.rip = _ from congrArg Cpu.rip a, BitVec.add_assoc]
    rfl
  change PointRoundArgumentView .addition s (step mulAddArgs[2]! next)
  rw [c, show next = _ from b, a]
  constructor <;> simp (config := {decide := true}) [pointRoundArgsAddress, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

theorem mulSetup_view (op : PointOperation) (s : Cpu) (alive : s.ms = none) :
    PointRoundArgumentView op s (run (mulSetupCode op) s) := by
  cases op
  · exact (pointAddSetup s alive).2.2
  · exact (pointDoubleSetup s alive).2.2

private theorem mulSetup_trace (op : PointOperation) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observeScalarCode (mulSetupCode op) s = observeScalarCode (mulSetupCode op) t := by
  cases op
  · have a := pointAddSetup s liveS
    have b := pointAddSetup t liveT
    change ([(s.rip, mulAddArgs[0]!, []), ((step mulAddArgs[0]! s).rip, move .rsi .rsp, []),
        ((step (move .rsi .rsp) (step mulAddArgs[0]! s)).rip, mulAddArgs[2]!, [])] : List Event) =
      [(t.rip, mulAddArgs[0]!, []), ((step mulAddArgs[0]! t).rip, move .rsi .rsp, []),
        ((step (move .rsi .rsp) (step mulAddArgs[0]! t)).rip, mulAddArgs[2]!, [])]
    rw [a.1, a.2.1, b.1, b.2.1, pc]
  · have a := pointDoubleSetup s liveS
    have b := pointDoubleSetup t liveT
    change ([(s.rip, move .rdi .rsp, []), ((step (move .rdi .rsp) s).rip, move .rsi .rsp, [])] : List Event) =
      [(t.rip, move .rdi .rsp, []), ((step (move .rdi .rsp) t).rip, move .rsi .rsp, [])]
    rw [a.1, b.1, pc]

theorem pushed_preserves (s : Cpu) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + 5#64 + disp) = true) (r : GPR) (safe : r ≠ .rsp) :
    (step (seedCall disp) s).regs.get r = s.regs.get r := by
  change (step ⟨.call (.rel disp), 5⟩ s).regs.get r = s.regs.get r
  rw [Crypto.HMACSHA256.X86_64.direct_call s disp live target]
  simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne, Ne.symm safe]

set_option maxRecDepth 8192 in
theorem mulRoundCall_linkedTracePublic_count {windows base authS authT s t} (op : PointOperation)
    (first : PointMulAccess (imageBase windows base .pointMul) authS s (mulSetupCode op))
    (second : PointMulAccess (imageBase windows base .pointMul) authT t (mulSetupCode op))
    (callS : MachineSeedCallView pointDecode pointMulImage (imageBase windows base .pointMul) authS
      (run (mulSetupCode op) s) (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) s)) (mulSetupDisplacement op))
    (callT : MachineSeedCallView pointDecode pointMulImage (imageBase windows base .pointMul) authT
      (run (mulSetupCode op) t) (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) t)) (mulSetupDisplacement op))
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ e, LinkedReplay windows base authS s e (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) s)) ∧
      LinkedReplay windows base authT t e (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) t)) ∧ e.length ≤ 16 := by
  let atS := run (mulSetupCode op) s
  let atT := run (mulSetupCode op) t
  let disp := mulSetupDisplacement op
  have argsS := LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace first)
  have argsT := LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace second)
  have va := mulSetup_view op s liveS
  have vb := mulSetup_view op t liveT
  have site := va.pc.trans ((congrArg (fun x => x + (match op with | .addition => 19#64 | .doubling => 6#64)) pc).trans vb.pc.symm)
  have stack := va.stack.trans (sp.trans vb.stack.symm)
  have trace : ([(atS.rip, seedCall disp, seedCallAccess atS)] : List Event) =
      [(atT.rip, seedCall disp, seedCallAccess atT)] := by
    have siteEq : atS.rip = atT.rip := site
    have stackEq : atS.regs.get .rsp = atT.regs.get .rsp := stack
    rw [siteEq]
    simp [seedCallAccess, stackEq]
  have branchS : LinkedReplay windows base authS atS [(atS.rip, seedCall disp, seedCallAccess atS)] (step (seedCall disp) atS) :=
    .step .pointMul callS.fetched (.direct disp callS.live) callS.grant (.nil _)
  have branchT : LinkedReplay windows base authT atT [(atT.rip, seedCall disp, seedCallAccess atT)] (step (seedCall disp) atT) :=
    .step .pointMul callT.fetched (.direct disp callT.live) callT.grant (.nil _)
  have args := mulSetup_trace op pc liveS liveT
  refine ⟨_, argsS.append branchS, (args.symm ▸ argsT).append (trace.symm ▸ branchT), ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, (scalarAccessTrace first).event_count]
  cases op <;> decide +kernel

set_option maxRecDepth 8192 in
theorem mulRoundCall_linkedTracePublic {windows base authS authT s t} (op : PointOperation)
    (first : PointMulAccess (imageBase windows base .pointMul) authS s (mulSetupCode op))
    (second : PointMulAccess (imageBase windows base .pointMul) authT t (mulSetupCode op))
    (callS : MachineSeedCallView pointDecode pointMulImage (imageBase windows base .pointMul) authS
      (run (mulSetupCode op) s) (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) s)) (mulSetupDisplacement op))
    (callT : MachineSeedCallView pointDecode pointMulImage (imageBase windows base .pointMul) authT
      (run (mulSetupCode op) t) (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) t)) (mulSetupDisplacement op))
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ e, LinkedReplay windows base authS s e (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) s)) ∧
      LinkedReplay windows base authT t e (step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) t)) := by
  obtain ⟨e, ps, pt, _⟩ := mulRoundCall_linkedTracePublic_count op first second callS callT liveS liveT pc sp
  exact ⟨e, ps, pt⟩

def mulPointCalled (op : PointOperation) (s : Cpu) : Cpu :=
  step (seedCall (mulSetupDisplacement op)) (run (mulSetupCode op) s)

def mulPointCallOffset (op : PointOperation) : Nat :=
  match op with
  | .doubling => 369
  | .addition => 393

theorem mulPointCall_linkedTracePublic_count {windows base authS authT s t} (op : PointOperation)
    (first : PointMulAccess (imageBase windows base .pointMul) authS s (mulSetupCode op))
    (second : PointMulAccess (imageBase windows base .pointMul) authT t (mulSetupCode op))
    (callS : Crypto.SHA512Block.X86_64.SeedCallPlacement pointMulImage (imageBase windows base .pointMul)
      authS (run (mulSetupCode op) s) (mulPointCallOffset op) (mulSetupDisplacement op))
    (callT : Crypto.SHA512Block.X86_64.SeedCallPlacement pointMulImage (imageBase windows base .pointMul)
      authT (run (mulSetupCode op) t) (mulPointCallOffset op) (mulSetupDisplacement op))
    (coreS : PointCorePlacement op (imageBase windows base (pointRoutine op)) authS (mulPointCalled op s))
    (coreT : PointCorePlacement op (imageBase windows base (pointRoutine op)) authT (mulPointCalled op t))
    (readS : PointDataPlacement op (mulPointCalled op s)) (readT : PointDataPlacement op (mulPointCalled op t))
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ e, LinkedReplay windows base authS s e (pointReturned op (mulPointCalled op s)) ∧
      LinkedReplay windows base authT t e (pointReturned op (mulPointCalled op t)) ∧ e.length ≤ 131344 := by
  let readyS := run (mulSetupCode op) s
  let readyT := run (mulSetupCode op) t
  let delta := mulSetupDisplacement op
  have fits : mulPointCallOffset op < 2^64 := by cases op <;> decide
  have decoded : Crypto.X86_64.FieldReplay.decodeAt pointDecode pointMulImage (mulPointCallOffset op) =
      some (seedCall delta) := by cases op <;> decide +kernel
  have firstCall := Crypto.SHA512Block.X86_64.machineSeedCall_replays _ _ _ _ readyS _ delta fits decoded callS
  have secondCall := Crypto.SHA512Block.X86_64.machineSeedCall_replays _ _ _ _ readyT _ delta fits decoded callT
  obtain ⟨_, pathS, pathT, argsCount⟩ := mulRoundCall_linkedTracePublic_count op first second firstCall secondCall liveS liveT pc sp
  have atS := mulSetup_view op s liveS
  have atT := mulSetup_view op t liveT
  have stack := atS.stack.trans (sp.trans atT.stack.symm)
  have cursor : readyS.rip = readyT.rip := callS.site.trans callT.site.symm
  have entryPC := firstCall.pc.trans ((congrArg (fun p => p + 5#64 + delta) cursor).trans secondCall.pc.symm)
  have entrySP := firstCall.stack.trans ((congrArg (fun p => p - 8#64) stack).trans secondCall.stack.symm)
  have kept (r : GPR) (h : r ≠ .rsp) : (mulPointCalled op s).regs.get r = (mulPointCalled op t).regs.get r ↔
      readyS.regs.get r = readyT.regs.get r := by
    change (step (seedCall delta) readyS).regs.get r = (step (seedCall delta) readyT).regs.get r ↔ _
    rw [pushed_preserves _ _ callS.live callS.canonical r h, pushed_preserves _ _ callT.live callT.canonical r h]
  have outEq := atS.output.trans ((congrArg (fun p => p + (match op with | .doubling => 0#64 | .addition => 128#64)) sp).trans atT.output.symm)
  have leftEq := atS.left.trans (sp.trans atT.left.symm)
  obtain ⟨_, bodyS, bodyT, bodyCount⟩ := pointCore_linkedTracePublic_count op coreS coreT readS readT entryPC entrySP
    ((kept .rdi (by decide)).2 outEq) ((kept .rsi (by decide)).2 leftEq)
    (fun h => (kept .rdx (by decide)).2 ((atS.right h).trans ((congrArg (· + 256#64) sp).trans (atT.right h).symm)))
    firstCall.live secondCall.live
  refine ⟨_, pathS.append bodyS, pathT.append bodyT, ?_⟩
  simp only [List.length_append]
  omega

set_option maxRecDepth 8192 in
theorem mulPointCall_linkedTracePublic {windows base authS authT s t} (op : PointOperation)
    (first : PointMulAccess (imageBase windows base .pointMul) authS s (mulSetupCode op))
    (second : PointMulAccess (imageBase windows base .pointMul) authT t (mulSetupCode op))
    (callS : Crypto.SHA512Block.X86_64.SeedCallPlacement pointMulImage (imageBase windows base .pointMul)
      authS (run (mulSetupCode op) s) (mulPointCallOffset op) (mulSetupDisplacement op))
    (callT : Crypto.SHA512Block.X86_64.SeedCallPlacement pointMulImage (imageBase windows base .pointMul)
      authT (run (mulSetupCode op) t) (mulPointCallOffset op) (mulSetupDisplacement op))
    (coreS : PointCorePlacement op (imageBase windows base (pointRoutine op)) authS (mulPointCalled op s))
    (coreT : PointCorePlacement op (imageBase windows base (pointRoutine op)) authT (mulPointCalled op t))
    (readS : PointDataPlacement op (mulPointCalled op s)) (readT : PointDataPlacement op (mulPointCalled op t))
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ e, LinkedReplay windows base authS s e (pointReturned op (mulPointCalled op s)) ∧
      LinkedReplay windows base authT t e (pointReturned op (mulPointCalled op t)) := by
  obtain ⟨e, ps, pt, _⟩ := mulPointCall_linkedTracePublic_count op first second callS callT coreS coreT readS readT liveS liveT pc sp
  exact ⟨e, ps, pt⟩

end Crypto.Ed25519.PublicKey.X86_64
