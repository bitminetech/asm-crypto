import Proofs.Ed25519PublicKey.X86CallerPowerFinish

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack caller_enter_execution entered_caller_state)

structure PowerCallPublicArgs (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  source : s.regs.get .rdi = t.regs.get .rdi
  dest : s.regs.get .rdx = t.regs.get .rdx
  table : s.regs.get .rsi = t.regs.get .rsi

private theorem powerSaved_public (s : Cpu) (live : s.ms = none) :
    let saved := powerSaved s
    saved.rip = s.rip + 14#64 ∧ saved.regs.get .rsp = callerStack s 72#64 ∧ saved.regs.get .rdi = s.regs.get .rdi := by
  have made := caller_enter_execution s 72#64 4 live
  have view := entered_caller_state s 72#64 4
  change (powerSaved s).rip = _ ∧ (powerSaved s).regs.get .rsp = _ ∧ (powerSaved s).regs.get .rdi = _
  rw [show powerSaved s = _ from made, view.2.1, view.2.2.1, Regs.get_set_same,
    Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ .rdi)]
  exact ⟨rfl, rfl, rfl⟩

private theorem powerRoundTraceMatch {windows root authS authT s t}
    (a : PowerCallerStart windows root authS s) (b : PowerCallerStart windows root authT t)
    (args : PowerCallPublicArgs s t) (i : Fin 255) :
    PowerRoundPublicMatch
      (powerPrefix (imageBase windows root .fieldPower) s i.val)
      (powerPrefix (imageBase windows root .fieldPower) t i.val) := by
  let base := imageBase windows root .fieldPower
  let sa := powerPrefix base s i.val
  let sb := powerPrefix base t i.val
  have saRun := callerPowerLoop_fromStart a.input.initial a.input.memory a.input.table i.val (by have := i.isLt; omega)
  have sbRun := callerPowerLoop_fromStart b.input.initial b.input.memory b.input.table i.val (by have := i.isLt; omega)
  have sp : sa.regs.get .rsp = sb.regs.get .rsp := saRun.stack.trans
    (a.entry.stack.trans ((congrArg (fun sp => sp - 48#64 - 72#64) args.stack).trans
      (b.entry.stack.symm.trans sbRun.stack.symm)))
  have ptr : sa.regs.get .r13 = sb.regs.get .r13 :=
    saRun.exponent.trans (a.args.table.trans (args.table.trans (b.args.table.symm.trans sbRun.exponent.symm)))
  let j := exponentRound i
  have ca : sa.regs.get .r12 = BitVec.ofNat 64 j.val := by simpa only [if_pos i.isLt] using saRun.counter
  have cb : sb.regs.get .r12 = BitVec.ofNat 64 j.val := by simpa only [if_pos i.isLt] using sbRun.counter
  have pcs : sa.rip = base + 96#64 := by simpa only [if_pos i.isLt] using saRun.pc
  have pct : sb.rip = base + 96#64 := by simpa only [if_pos i.isLt] using sbRun.pc
  have ma := a.input.memory.follow saRun.path saRun.stack
  have mb := b.input.memory.follow sbRun.path sbRun.stack
  have ta := a.input.table.follow saRun.path saRun.exponent
  have tb := b.input.table.follow sbRun.path sbRun.exponent
  have aa := callerPowerSquareStage j ma pcs saRun.live ca
  have ba := callerPowerSquareStage j mb pct sbRun.live cb
  have ab := callerPowerPrefix j ma ta pcs saRun.live ca
  have bb := callerPowerPrefix j mb tb pct sbRun.live cb
  exact ⟨pcs.trans pct.symm, sp, saRun.live, sbRun.live,
    aa.table.trans (ptr.trans ba.table.symm), ab.stack.trans (sp.trans bb.stack.symm)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
theorem callerPower_traceMatch {windows root authS authT s t}
    (a : CallerPowerMemory windows root authS s) (b : CallerPowerMemory windows root authT t)
    (args : PowerCallPublicArgs s t) :
    PowerCallerPublicMatch (imageBase windows root .fieldPower) s t := by
  have pc := a.entry.pc.trans b.entry.pc.symm
  have earlyS := powerSaved_public s a.entry.live
  have earlyT := powerSaved_public t b.entry.live
  have early := (congrArg (fun sp => sp - 48#64 - 72#64) args.stack)
  have first := callerPowerStart_fromMemory a
  have second := callerPowerStart_fromMemory b
  have endS := callerPowerLoop_fromStart first.input.initial first.input.memory first.input.table 255 (by decide)
  have endT := callerPowerLoop_fromStart second.input.initial second.input.memory second.input.table 255 (by decide)
  have laterS := callerPower_fromMemory a
  have laterT := callerPower_fromMemory b
  exact ⟨pc, args.stack, earlyS.1.trans ((congrArg (· + 14#64) pc).trans earlyT.1.symm),
    earlyS.2.1.trans (early.trans earlyT.2.1.symm), earlyS.2.2.trans (args.source.trans earlyT.2.2.symm),
    fun i => powerRoundTraceMatch first second args i,
    endS.pc.trans endT.pc.symm,
    endS.stack.trans (first.entry.stack.trans (early.trans (second.entry.stack.symm.trans endT.stack.symm))),
    endS.output.trans (first.args.target.trans (args.dest.trans (second.args.target.symm.trans endT.output.symm))),
    laterS.outputPC.trans laterT.outputPC.symm, laterS.outputSP.trans (early.trans laterT.outputSP.symm)⟩

end Crypto.Ed25519.PublicKey.X86_64
