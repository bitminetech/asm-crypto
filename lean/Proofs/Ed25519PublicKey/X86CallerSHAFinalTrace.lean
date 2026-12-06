import Proofs.Ed25519PublicKey.X86CallerSHAFinalReturn
import Proofs.Ed25519PublicKey.X86LinkedHashTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)

private theorem finalSave_context {base auth s seed} (ready : CallerSHAZeroPad base auth s seed) :
    (finalSaved s).regs.get .rdi = s.regs.get .rdi := by
  rw [show finalSaved s = _ from caller_enter_execution s 8#64 4 ready.marker.before.live,
    (entered_caller_state s 8#64 4).2.2.1]
  exact Regs.get_set_ne _ _ _ _ (by decide)

private structure FinalPreludeCursors (base : Val) (s : Cpu) : Prop where
  context : (finalSaved s).regs.get .rdi = s.regs.get .rdi
  paddedContext : (finalPadded s).regs.get .rbx = s.regs.get .rdi
  skippedContext : (finalSkipped s).regs.get .rbx = s.regs.get .rdi
  skippedBuffer : (finalSkipped s).regs.get .r12 = s.regs.get .rdi + 72#64
  skippedPC : (finalSkipped s).rip = base + 109#64
  lengthPC : (finalLength s).rip = base + 140#64

set_option maxRecDepth 8192 in
private theorem finalPrelude_cursors {base auth s seed}
    (ready : CallerSHAZeroPad base auth s seed) : FinalPreludeCursors base s := by
  have exit := seedSHAFinalPaddingExit ready
  have guard := shaFinalBlockGuard_effect (finalPadded s) exit.live exit.count (by
    rw [show (finalPadded s).rip = _ from exit.pc, BitVec.add_assoc]
    exact (exit.code.code 109 (by decide +kernel)).1)
  have choosePC : (finalSkipped s).rip = base + 109#64 := by
    rw [show (finalSkipped s).rip = _ from guard.pc, exit.pc, BitVec.add_assoc]
    rfl
  have count : (finalSkipped s).mem.readSize .q ((finalSkipped s).regs.get .rbx + 64#64) = 32#64 := by
    rw [show (finalSkipped s).mem = _ from guard.memory, show (finalSkipped s).regs = _ from guard.registers,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
    exact exit.count
  have encoded := finalLengthRead_effect (finalSkipped s) guard.live count
  have stored := finalLengthStore_effect (finalLengthReady (finalSkipped s)) encoded.live
  have shape : finalLength s = finalLengthDone (finalSkipped s) := by
    unfold finalLength finalLengthDone finalLengthReady run
    rw [← List.foldl_append]
    rfl
  have ctx := finalSave_context ready
  have paddedCtx : (finalPadded s).regs.get .rbx = s.regs.get .rdi :=
    (zeroFinished_keepsReg (finalMarked s) ready.zeroes.input .rbx (by decide)).trans (ready.view.ctx.trans ctx)
  have paddedBuffer : (finalPadded s).regs.get .r12 = s.regs.get .rdi + 72#64 :=
    (zeroFinished_keepsReg (finalMarked s) ready.zeroes.input .r12 (by decide)).trans
      (ready.view.buffer.trans (congrArg (· + 72#64) ctx))
  refine ⟨ctx, paddedCtx, ?_, ?_, choosePC, ?_⟩
  · rw [show (finalSkipped s).regs = _ from guard.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbx)]
    exact paddedCtx
  · rw [show (finalSkipped s).regs = _ from guard.registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12)]
    exact paddedBuffer
  · rw [shape, finalLengthDone, stored.pc, encoded.pc, choosePC]
    simp only [BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
theorem callerFinalPrelude_traceMatch {base a b s t seedS seedT}
    (left : CallerSHAZeroPad base a s seedS) (right : CallerSHAZeroPad base b t seedT)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ctx : s.regs.get .rdi = t.regs.get .rdi) :
    SeedFinalPreludePublicMatch s t := by
  have m := finalPrelude_cursors left
  have n := finalPrelude_cursors right
  have sx := seedSHAFinalPaddingExit left
  have sy := seedSHAFinalPaddingExit right
  have saved := m.context.trans (ctx.trans n.context.symm)
  exact ⟨left.marker.before.pc.trans right.marker.before.pc.symm, sp,
    left.marker.ready.pc.trans right.marker.ready.pc.symm, saved,
    left.marker.ready.count, right.marker.ready.count,
    left.zeroes.pc.trans right.zeroes.pc.symm,
    left.view.buffer.trans ((congrArg (· + 72#64) saved).trans right.view.buffer.symm),
    left.zeroes.input, right.zeroes.input, sx.pc.trans sy.pc.symm,
    m.paddedContext.trans (ctx.trans n.paddedContext.symm), m.skippedPC.trans n.skippedPC.symm,
    m.skippedContext.trans (ctx.trans n.skippedContext.symm),
    m.skippedBuffer.trans ((congrArg (· + 72#64) ctx).trans n.skippedBuffer.symm),
    m.lengthPC.trans n.lengthPC.symm⟩

set_option maxRecDepth 8192 in
theorem callerFinal_traceMatch {windows base a b rootS rootT s t seedS seedT}
    (left : CallerSHAEmitPrefix (imageBase windows base .shaFinal) a rootS s seedS)
    (right : CallerSHAEmitPrefix (imageBase windows base .shaFinal) b rootT t seedT)
    (ls : CallerSHASeedCompression windows base a rootS s seedS)
    (lt : CallerSHASeedCompression windows base b rootT t seedT)
    (emittedS : CallerSHASeedEmit windows base a rootS s seedS)
    (emittedT : CallerSHASeedEmit windows base b rootT t seedT)
    (rootSP : rootS.regs.get .rsp = rootT.regs.get .rsp) :
    SeedFinalPublicMatch s t := by
  have sp := left.finalStack.trans ((congrArg (· - 656#64) rootSP).trans right.finalStack.symm)
  have ctx := left.source.trans ((congrArg (· - 648#64) rootSP).trans right.source.symm)
  have lsRegs := callerSHAEmitRegisters left ls.block.link.data
  have ltRegs := callerSHAEmitRegisters right lt.block.link.data
  have pc : (finalCompressed s).rip = (finalCompressed t).rip := ls.block.returnPC.trans lt.block.returnPC.symm
  exact ⟨callerFinalPrelude_traceMatch left.ready right.ready sp ctx,
    left.dispatch.stack.trans ((congrArg (· - 56#64) sp).trans right.dispatch.stack.symm),
    ⟨⟨left.dispatch.pc.trans right.dispatch.pc.symm,
      left.blockStack.trans ((congrArg (· - 64#64) sp).trans right.blockStack.symm),
      left.dispatch.buffer.trans ((congrArg (· + 72#64) ctx).trans right.dispatch.buffer.symm)⟩,
      left.dispatch.context.trans (ctx.trans right.dispatch.context.symm)⟩,
    pc,
    lsRegs.sourceStack.trans ((congrArg (· - 648#64) rootSP).trans ltRegs.sourceStack.symm),
    lsRegs.destination.trans ((congrArg (· - 248#64) rootSP).trans ltRegs.destination.symm),
    (finalEmit_pc _ lsRegs.live).trans ((congrArg (· + 87#64) pc).trans (finalEmit_pc _ ltRegs.live).symm),
    emittedS.stack.trans ((congrArg (· - 712#64) rootSP).trans emittedT.stack.symm)⟩

end Crypto.Ed25519.PublicKey.X86_64
