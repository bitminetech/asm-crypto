import Proofs.Ed25519PublicKey.X86PowerTrace
import Proofs.Ed25519PublicKey.X86PointMulRoundTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64 (MachineSeedCallView SeedCallPlacement seedCall seedCallAccess)

def powerFieldArgs (square : Bool) := if square then powerSquareArgs else powerProductArgs
def powerFieldDisplacement (square : Bool) := if square then powerSquareDisplacement else powerProductDisplacement

structure PowerFieldArgsView (s ready : Cpu) (square : Bool) : Prop where
  pc : ready.rip = s.rip + (if square then 15#64 else 13#64)
  stack : ready.regs.get .rsp = s.regs.get .rsp
  output : ready.regs.get .rdi = s.regs.get .rsp + 32#64
  left : ready.regs.get .rsi = s.regs.get .rsp + 32#64
  right : ready.regs.get .rdx = s.regs.get .rsp + (if square then 32#64 else 0#64)

private def stackLea (r : GPR) : Instr := ⟨.lea .q r {base := some .rsp, disp := 32#64}, 5⟩

private theorem stackLea_effect (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (stackLea r) s = {s with regs := s.regs.set r (s.regs.get .rsp + 32#64), rip := s.rip + 5#64} := by
  unfold stackLea
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

set_option maxRecDepth 8192 in
private theorem powerSetup_view (square : Bool) (s : Cpu) (live : s.ms = none) :
    PowerFieldArgsView s (run (powerFieldArgs square) s) square := by
  let first := step (stackLea .rdi) s
  let second := step (stackLea .rsi) first
  have firstState := stackLea_effect s .rdi live
  have secondState := stackLea_effect first .rsi ((congrArg Cpu.ms firstState).trans live)
  have secondLive : second.ms = none :=
    (congrArg Cpu.ms secondState).trans ((congrArg Cpu.ms firstState).trans live)
  cases square
  · change PowerFieldArgsView s (step (Crypto.Poly1305.X86_64.move .rdx .rsp) second) false
    rw [Crypto.Poly1305.X86_64.move_effect _ _ _ secondLive, show second = _ from secondState, show first = _ from firstState]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  · change PowerFieldArgsView s (step (stackLea .rdx) second) true
    rw [stackLea_effect _ _ secondLive, show second = _ from secondState, show first = _ from firstState]
    constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem powerSetupObserved (square : Bool) {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    observeScalarCode (powerFieldArgs square) s = observeScalarCode (powerFieldArgs square) t := by
  let first : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 32#64}, 5⟩
  let second : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩
  have positions (u : Cpu) (live : u.ms = none) :
      (step first u).rip = u.rip + 5#64 ∧ (step second (step first u)).rip = u.rip + 5#64 + 5#64 := by
    have a : step first u = {u with regs := u.regs.set .rdi (u.regs.get .rsp + 32#64), rip := u.rip + 5#64} := by
      change step ⟨.lea .q .rdi {base := some .rsp, disp := 32#64}, 5⟩ u = _
      rw [step_lea _ _ _ live rfl]
      simp [Ea.offset, Value.writeView_q]
    have ready : (step first u).ms = none := (congrArg Cpu.ms a).trans live
    refine ⟨congrArg Cpu.rip a, ?_⟩
    change (step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ (step first u)).rip = _
    rw [step_lea _ _ _ ready rfl, show (step first u).rip = _ from congrArg Cpu.rip a]
  have one := positions s ls
  have two := positions t lt
  cases square <;>
    change [(s.rip, first, []), ((step first s).rip, second, []), ((step second (step first s)).rip, _, [])] =
      [(t.rip, first, []), ((step first t).rip, second, []), ((step second (step first t)).rip, _, [])] <;>
    rw [one.1, one.2, two.1, two.2, pc]

private theorem linkedOffset (windows : Bool) (base : Val) :
    imageBase windows base .fieldPower + 368#64 = imageBase windows base .fieldMul := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem powerFieldCall_linkedTracePublic_count {windows base a b s t} (square : Bool)
    (disp : Val)
    (sa : PowerAccess (imageBase windows base .fieldPower) a s (powerFieldArgs square))
    (ta : PowerAccess (imageBase windows base .fieldPower) b t (powerFieldArgs square))
    (cs : MachineSeedCallView pointDecode powerImage (imageBase windows base .fieldPower)
      a (run (powerFieldArgs square) s) (step (seedCall disp) (run (powerFieldArgs square) s)) disp)
    (ct : MachineSeedCallView pointDecode powerImage (imageBase windows base .fieldPower)
      b (run (powerFieldArgs square) t) (step (seedCall disp) (run (powerFieldArgs square) t)) disp)
    (ws : canonical ((run (powerFieldArgs square) s).rip + 5#64 + disp) = true)
    (wt : canonical ((run (powerFieldArgs square) t).rip + 5#64 + disp) = true)
    (readyS : (run (powerFieldArgs square) s).ms = none) (readyT : (run (powerFieldArgs square) t).ms = none)
    (fs : FieldPlacement .mul (imageBase windows base .fieldPower + 368#64) a (step (seedCall disp) (run (powerFieldArgs square) s)))
    (ft : FieldPlacement .mul (imageBase windows base .fieldPower + 368#64) b (step (seedCall disp) (run (powerFieldArgs square) t)))
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    let called (u : Cpu) := step (seedCall disp) (run (powerFieldArgs square) u)
    let final (u : Cpu) := execute (fieldOperations .mul) (called u)
    ∃ es, LinkedReplay windows base a s es (final s) ∧ LinkedReplay windows base b t es (final t) ∧
      (final s).rip = (final t).rip ∧ (final s).regs.get .rsp = s.regs.get .rsp ∧
      (final t).regs.get .rsp = t.regs.get .rsp ∧ es.length ≤ 4096 := by
  let ready (u : Cpu) := run (powerFieldArgs square) u
  let called (u : Cpu) := step (seedCall disp) (ready u)
  have viewS := powerSetup_view square s ls
  have viewT := powerSetup_view square t lt
  have site : (ready s).rip = (ready t).rip := viewS.pc.trans
    ((congrArg (· + (if square then 15#64 else 13#64)) pc).trans viewT.pc.symm)
  have stack : (ready s).regs.get .rsp = (ready t).regs.get .rsp := viewS.stack.trans (sp.trans viewT.stack.symm)
  have prepS := LinkedReplay.fromScalar (routine := .fieldPower) (fun _ => rfl) (scalarAccessTrace sa)
  have prepT := LinkedReplay.fromScalar (routine := .fieldPower) (fun _ => rfl) (scalarAccessTrace ta)
  have jumpS : LinkedReplay windows base a (ready s) [( (ready s).rip, seedCall disp, seedCallAccess (ready s))] (called s) :=
    .step .fieldPower cs.fetched (.direct disp cs.live) cs.grant (.nil _)
  have jumpT : LinkedReplay windows base b (ready t) [( (ready t).rip, seedCall disp, seedCallAccess (ready t))] (called t) :=
    .step .fieldPower ct.fetched (.direct disp ct.live) ct.grant (.nil _)
  have obs : ([( (ready s).rip, seedCall disp, seedCallAccess (ready s))] : List Event) =
      [( (ready t).rip, seedCall disp, seedCallAccess (ready t))] := by simp only [seedCallAccess, site, stack]
  have calledRegs (r : GPR) (preserved : r ≠ .rsp) (eq : (ready s).regs.get r = (ready t).regs.get r) :
      (called s).regs.get r = (called t).regs.get r :=
    (pushed_preserves (ready s) disp readyS ws r preserved).trans
      (eq.trans (pushed_preserves (ready t) disp readyT wt r preserved).symm)
  have matchArgs : FieldPublicAddresses (called s) (called t) :=
    ⟨cs.stack.trans ((congrArg (· - 8#64) stack).trans ct.stack.symm),
      calledRegs .rsi (by decide) (viewS.left.trans ((congrArg (· + 32#64) sp).trans viewT.left.symm)),
      calledRegs .rdx (by decide) (viewS.right.trans ((congrArg (· + (if square then 32#64 else 0#64)) sp).trans viewT.right.symm)),
      calledRegs .rdi (by decide) (viewS.output.trans ((congrArg (· + 32#64) sp).trans viewT.output.symm))⟩
  have shiftedS : FieldPlacement .mul (imageBase windows base .fieldMul) a (called s) := linkedOffset windows base ▸ fs
  have shiftedT : FieldPlacement .mul (imageBase windows base .fieldMul) b (called t) := linkedOffset windows base ▸ ft
  obtain ⟨_, mulS, mulT, mulCount⟩ := field_linkedTracePublic_count .mul shiftedS shiftedT matchArgs
  have abiS := fieldMul_result fs
  have abiT := fieldMul_result ft
  have retS := abiS.link.trans cs.returnWord
  have retT := abiT.link.trans ct.returnWord
  have prep := powerSetupObserved square ls lt pc
  have restoreS := abiS.stack.trans ((congrArg (· + 8#64) cs.stack).trans ((BitVec.sub_add_cancel _ _).trans viewS.stack))
  have restoreT := abiT.stack.trans ((congrArg (· + 8#64) ct.stack).trans ((BitVec.sub_add_cancel _ _).trans viewT.stack))
  refine ⟨_, (prepS.append jumpS).append mulS, ((prep.symm ▸ prepT).append (obs.symm ▸ jumpT)).append mulT,
    retS.trans ((congrArg (· + 5#64) site).trans retT.symm), restoreS, restoreT, ?_⟩
  have prepCount : (powerFieldArgs square).length ≤ 15 := by cases square <;> decide +kernel
  have leafCount : (fieldOperations .mul).length ≤ 4080 := by decide +kernel
  simp only [List.length_append, List.length_cons, List.length_nil, (scalarAccessTrace sa).event_count, mulCount]
  omega

set_option maxRecDepth 8192 in
theorem powerFieldCall_linkedTracePublic {windows base a b s t} (square : Bool)
    (disp : Val)
    (sa : PowerAccess (imageBase windows base .fieldPower) a s (powerFieldArgs square))
    (ta : PowerAccess (imageBase windows base .fieldPower) b t (powerFieldArgs square))
    (cs : MachineSeedCallView pointDecode powerImage (imageBase windows base .fieldPower)
      a (run (powerFieldArgs square) s) (step (seedCall disp) (run (powerFieldArgs square) s)) disp)
    (ct : MachineSeedCallView pointDecode powerImage (imageBase windows base .fieldPower)
      b (run (powerFieldArgs square) t) (step (seedCall disp) (run (powerFieldArgs square) t)) disp)
    (ws : canonical ((run (powerFieldArgs square) s).rip + 5#64 + disp) = true)
    (wt : canonical ((run (powerFieldArgs square) t).rip + 5#64 + disp) = true)
    (readyS : (run (powerFieldArgs square) s).ms = none) (readyT : (run (powerFieldArgs square) t).ms = none)
    (fs : FieldPlacement .mul (imageBase windows base .fieldPower + 368#64) a (step (seedCall disp) (run (powerFieldArgs square) s)))
    (ft : FieldPlacement .mul (imageBase windows base .fieldPower + 368#64) b (step (seedCall disp) (run (powerFieldArgs square) t)))
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    let called (u : Cpu) := step (seedCall disp) (run (powerFieldArgs square) u)
    let final (u : Cpu) := execute (fieldOperations .mul) (called u)
    ∃ es, LinkedReplay windows base a s es (final s) ∧ LinkedReplay windows base b t es (final t) ∧
      (final s).rip = (final t).rip ∧ (final s).regs.get .rsp = s.regs.get .rsp ∧
      (final t).regs.get .rsp = t.regs.get .rsp := by
  obtain ⟨ev, ps, pt, rpc, rs, rt, _⟩ := powerFieldCall_linkedTracePublic_count square disp sa ta cs ct ws wt
    readyS readyT fs ft ls lt pc sp
  exact ⟨ev, ps, pt, rpc, rs, rt⟩

end Crypto.Ed25519.PublicKey.X86_64
