import Proofs.SHA512Update.X86CallSites
import Proofs.SHA512Update.X86Short

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64 (Subcall authority snapshot returned CompressorResult argumentBlocks)
open Crypto.SHA512Blocks.X86_64.Caller
  (LinkedReplay LinkedPath RepairedUpdatePath AuthorityFlows updateFetch matchedFragment matchedCall linkedCompressor RepairedUpdateAccess
    fullBuffers fullArgs fullCall fullEntry fullCount fullDecode fullBuffers_effect countArgs_effect call_operands
    storeCount pointCount dynamic_count_prepared UpdateTailPlacement TailCopyInput tailCopyStart tailCopied tailReturned)

private theorem direct_buffers_observed {s t : Cpu} (aliveS : s.ms = none) (aliveT : t.ms = none)
    (pc : s.rip = t.rip) : blockObservation fullBuffers s = blockObservation fullBuffers t := by
  simp (config := {decide := true}) [fullBuffers, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, step, Cpu.stopped, aliveS, aliveT, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Flags.shiftCount, pc]

private theorem direct_count_observed {s t : Cpu} (aliveS : s.ms = none) (aliveT : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation fullArgs s = blockObservation fullArgs t := by
  simp (config := {decide := true}) [fullArgs, storeCount, pointCount, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, aliveS, aliveT, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip,
    Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, pc, stack]

def directPrepared (s : Cpu) := run fullBuffers s
def directTarget (s : Cpu) := fullEntry (directPrepared s)

structure DirectPlacement (root : Val) (rights : Authority) (s : Cpu) : Prop where
  pc : s.rip = root + 176#64 + 150#64
  live : s.ms = none
  buffers : RepairedUpdateAccess (root + 176#64) rights s fullBuffers
  args : RepairedUpdateAccess (root + 176#64) rights (directPrepared s) fullArgs
  call : SeedCallPlacement update (root + 176#64) rights (fullCall (directPrepared s)) 173 430#64
  core : Subcall (directTarget s) (s.regs.get .rdx)
  flow : AuthorityFlows (authority (directTarget s) (snapshot (directTarget s) (s.regs.get .rdx))) rights

structure DirectEntry (root : Val) (s t : Cpu) : Prop where
  target : t.rip = root + 784#64
  ret : t.mem.readSize .q (t.regs.get .rsp) = root + 354#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  context : t.regs.get .rdi = s.regs.get .rbx
  source : t.regs.get .rsi = s.regs.get .rbp
  countPointer : t.regs.get .rdx = s.regs.get .rsp
  count : t.mem.readSize .q (t.regs.get .rdx) = s.regs.get .rdx

theorem direct_entry {root rights s} (g : DirectPlacement root rights s) :
    DirectEntry root s (directTarget s) := by
  let mid := directPrepared s
  let call := fullCall mid
  let core := directTarget s
  have prep := fullBuffers_effect s g.live
  have args := countArgs_effect mid prep.2.1
  have called := seedCall_replays update (root + 176#64) rights call 173 430#64
    (by decide) fullDecode.2.2.2 g.call
  have regs := call_operands call 430#64 g.call.live g.call.canonical
  have count := fullCount mid prep.2.1 g.call.canonical
  have stack := (dynamic_count_prepared mid prep.2.1).2.2.1.trans prep.2.2.1
  have position : call.rip = root + 176#64 + 173#64 := g.call.site
  refine ⟨?_, ?_, called.stack.trans (congrArg (· - 8#64) stack),
    regs.1.trans (args.2.1.trans prep.2.2.2.1),
    regs.2.1.trans (args.2.2.1.trans prep.2.2.2.2.1),
    count.1.trans prep.2.2.1, count.2.trans prep.2.2.2.2.2.1⟩
  · rw [show core.rip = _ from called.pc, position]
    simp only [BitVec.add_assoc]
    rfl
  · rw [show core.mem.readSize .q (core.regs.get .rsp) = _ from called.returnWord, position]
    simp only [BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
theorem direct_compression_matched {root a b s t} (left : DirectPlacement root a s) (right : DirectPlacement root b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ctx : s.regs.get .rbx = t.regs.get .rbx)
    (data : s.regs.get .rbp = t.regs.get .rbp) (count : s.regs.get .rdx = t.regs.get .rdx) :
    let n := s.regs.get .rdx
    ∃ events, LinkedReplay root a s events (returned n.toNat (directTarget s)) ∧
      LinkedReplay root b t events (returned n.toNat (directTarget t)) ∧
      events.length ≤ 10008 * n.toNat + 40 := by
  have pc := left.pc.trans right.pc.symm
  have preS := fullBuffers_effect s left.live
  have preT := fullBuffers_effect t right.live
  have prePC := preS.1.trans ((congrArg (· + 16#64) pc).trans preT.1.symm)
  have preSP := preS.2.2.1.trans (sp.trans preT.2.2.1.symm)
  obtain ⟨_, bufS, bufT, nBuf⟩ := matchedFragment (updateFetch root) left.buffers right.buffers
    (direct_buffers_observed left.live right.live pc)
  obtain ⟨_, argsS, argsT, nArgs⟩ := matchedFragment (updateFetch root) left.args right.args
    (direct_count_observed preS.2.1 preT.2.1 prePC preSP)
  have callSP := (dynamic_count_prepared (directPrepared s) preS.2.1).2.2.1.trans
    (preSP.trans (dynamic_count_prepared (directPrepared t) preT.2.1).2.2.1.symm)
  obtain ⟨_, js, jt, nCall⟩ := matchedCall (updateFetch root) left.call right.call
    (by decide) fullDecode.2.2.2 callSP
  have x := direct_entry left
  have y := direct_entry right
  have target := x.target.trans y.target.symm
  have coreSP := x.stack.trans ((congrArg (· - 8#64) sp).trans y.stack.symm)
  have coreIn := x.source.trans (data.trans y.source.symm)
  have coreOut := x.context.trans (ctx.trans y.context.symm)
  have coreCount := x.countPointer.trans (sp.trans y.countPointer.symm)
  have sub : Subcall (directTarget t) (s.regs.get .rdx) := count.symm ▸ right.core
  obtain ⟨_, _, ranS, ranT, cost⟩ := left.core.publicTrace sub ⟨⟨target, coreSP, coreIn⟩, coreOut⟩ coreCount
  have flow : AuthorityFlows (authority (directTarget t) (snapshot (directTarget t) (s.regs.get .rdx))) b :=
    count.symm ▸ right.flow
  have coreS := linkedCompressor ranS x.target left.flow
  have coreT := linkedCompressor (target ▸ ranT) y.target flow
  refine ⟨_, (((bufS.append argsS).append js).append coreS), (((bufT.append argsT).append jt).append coreT), ?_⟩
  simp only [List.length_append, nBuf, nArgs, nCall]
  have fixed : fullBuffers.length + fullArgs.length + 1 = 8 := by decide +kernel
  omega

private theorem direct_buffers_keep (s : Cpu) (live : s.ms = none) :
    let t := run fullBuffers s
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r12 = s.regs.get .r12 ∧
      t.regs.get .rbp = s.regs.get .rbp + (s.regs.get .rdx <<< 7) := by
  simp (config := {decide := true}) [fullBuffers, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, Flags.shiftCount, Flags.addResult,
    BitVec.shiftLeft_eq, BitVec.add_comm]

private theorem direct_args_keep (s : Cpu) (live : s.ms = none) :
    let t := fullCall s
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r12 = s.regs.get .r12 ∧
      t.regs.get .rbp = s.regs.get .rbp := by
  simp (config := {decide := true}) [fullCall, fullArgs, storeCount, pointCount, step, Cpu.stopped,
    live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Ea.addr, Ea.offset]

private theorem direct_call_keep (s : Cpu) (live : s.ms = none)
    (pc : canonical (s.rip + 5#64 + 430#64) = true) :
    let t := step (seedCall 430#64) s
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r12 = s.regs.get .r12 ∧
      t.regs.get .rbp = s.regs.get .rbp := by
  rw [show step (seedCall 430#64) s = _ from Crypto.HMACSHA256.X86_64.direct_call s _ live pc]
  simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Regs.get_set_same, Regs.get_set_ne]

theorem update_linked {root rights s out} (path : RepairedUpdatePath (root + 176#64) rights s out) :
    LinkedPath root rights s out := by
  obtain ⟨_, _, native⟩ := path
  exact ⟨_, LinkedReplay.fromScalar (updateFetch root) native⟩

theorem no_buffer_direct_returns {root rights s r}
    (gate : FreshGate (root + 176#64) rights s) (active : updateLengthWord s >>> 7 ≠ 0#64)
    (dispatch : DirectPlacement root rights (afterGate s))
    (plan : UpdateTailPlacement (root + 176#64) rights
      (returned (updateLengthWord s >>> 7).toNat (directTarget (afterGate s))) r)
    (input : TailCopyInput (tailCopyStart (returned (updateLengthWord s >>> 7).toNat (directTarget (afterGate s)))) r)
    (restore : ReturnPlacement (root + 176#64) rights s
      (tailCopied (returned (updateLengthWord s >>> 7).toNat (directTarget (afterGate s))) r)) :
    let n := updateLengthWord s >>> 7
    let c := directTarget (afterGate s)
    let endBlock := returned n.toNat c
    let out := tailReturned endBlock r
    LinkedPath root rights s out ∧ ReturnResult s (tailCopied endBlock r) out ∧
      CompressorResult c endBlock (argumentBlocks (snapshot c n)) ∧
      (∀ i : Fin r, out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) =
        endBlock.mem.read (s.regs.get .rsi + updateOffsetWord s + (n <<< 7) + BitVec.ofNat 64 i.val)) ∧
      (∀ p, r ≤ (p - (s.regs.get .rdi + 72#64)).toNat → out.mem.read p = endBlock.mem.read p) := by
  let t := afterGate s
  let c := directTarget t
  let n := updateLengthWord s >>> 7
  let endBlock := returned n.toNat c
  obtain ⟨front, site, live, _, context, source, _, count, _⟩ := gate_from_fresh gate
  have entered : t.rip = root + 176#64 + 150#64 :=
    site.trans (congrArg (fun p : Val => root + 176#64 + p) (if_neg active))
  have dispatch : DirectPlacement root rights t :=
    ⟨entered, live, dispatch.buffers, dispatch.args, dispatch.call, dispatch.core, dispatch.flow⟩
  obtain ⟨_, coreReplay, _, _⟩ := direct_compression_matched dispatch dispatch rfl rfl rfl rfl
  have core := dispatch.core.result
  have nEq : t.regs.get .rdx = n := count
  have placed : LinkedPath root rights t endBlock := by
    change LinkedPath root rights t (returned n.toNat c)
    rw [← nEq]
    exact ⟨_, coreReplay⟩
  have functional : CompressorResult c endBlock (argumentBlocks (snapshot c n)) := by
    change CompressorResult c (returned n.toNat c) (argumentBlocks (snapshot c n))
    rw [← nEq]
    exact core
  have midLive := (fullBuffers_effect t live).2.1
  have a := direct_buffers_keep t live
  have b := direct_args_keep (directPrepared t) midLive
  have d := direct_call_keep (fullCall (directPrepared t)) dispatch.call.live dispatch.call.canonical
  have coreCtx : endBlock.regs.get .rbx = s.regs.get .rdi :=
    (functional.saved 0).trans (d.1.trans (b.1.trans (a.1.trans context)))
  have coreSource : endBlock.regs.get .rbp = s.regs.get .rsi + updateOffsetWord s + (n <<< 7) := by
    have p := (functional.saved 1).trans (d.2.2.trans (b.2.2.trans a.2.2))
    rw [source, count] at p
    exact p
  obtain ⟨tail, abi, bytes, outside⟩ := tail_returns plan functional.live input restore
  refine ⟨(update_linked front).trans (placed.trans (update_linked tail)), abi, functional, ?_, ?_⟩
  · intro i
    have copied := bytes i
    rw [coreCtx, coreSource] at copied
    exact copied
  · intro p away
    apply outside
    rwa [coreCtx]

end Crypto.SHA512Update.X86_64
