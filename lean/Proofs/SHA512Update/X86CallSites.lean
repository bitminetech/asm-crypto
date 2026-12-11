import Proofs.SHA512Update.X86Refill
import Proofs.SHA512Blocks.X86UpdateDispatch
import Proofs.SHA512Blocks.X86OrdinaryUpdateTrace

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.SHA512Blocks.X86_64.Caller
  (storeCount pointCount shortArgs shortCall singleton_count_prepared preserves_countWord RepairedUpdateAccess)

inductive BufferSite where
  | refill
  | unaligned

def BufferSite.offset : BufferSite → Nat
  | .refill => 109
  | .unaligned => 280

def BufferSite.delta : BufferSite → Val
  | .refill => 476#64
  | .unaligned => 305#64

def bufferArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.lea .q .rsi {base := some .rbx, disp := 72#64}, 4⟩]

def buffers (s : Cpu) := run bufferArgs s
def callStart (s : Cpu) := shortCall (buffers s)
def BufferSite.enter (site : BufferSite) (s : Cpu) := step (seedCall site.delta) (callStart s)

set_option maxRecDepth 8192 in
theorem BufferSite.checked (site : BufferSite) :
    (match site with
      | .refill => (update.drop 35).take 4
      | .unaligned => (update.drop 84).take 4).mapM seedDecode = some (bufferArgs ++ shortArgs) ∧
    decodeAt seedDecode update (site.offset + 18) = some (seedCall site.delta) := by
  cases site <;> decide +kernel

private theorem buffers_effect (s : Cpu) (live : s.ms = none) :
    (buffers s).rip = s.rip + 7#64 ∧ (buffers s).ms = none ∧
      (buffers s).mem = s.mem ∧ (buffers s).regs.get .rsp = s.regs.get .rsp ∧
      (buffers s).regs.get .rdi = s.regs.get .rbx ∧
      (buffers s).regs.get .rsi = s.regs.get .rbx + 72#64 := by
  simp (config := {decide := true}) [buffers, bufferArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView_q, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, Ea.addr, Ea.offset, BitVec.add_assoc]

private theorem singleton_registers (s : Cpu) (live : s.ms = none) :
    (shortCall s).rip = s.rip + 11#64 ∧ (shortCall s).regs.get .rdi = s.regs.get .rdi ∧
      (shortCall s).regs.get .rsi = s.regs.get .rsi := by
  simp (config := {decide := true}) [shortCall, shortArgs, storeCount, pointCount, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Value.writeView_q, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Ea.addr, Ea.offset, BitVec.add_assoc]

structure BufferEntry (site : BufferSite) (base : Val) (s t : Cpu) : Prop where
  target : t.rip = base + 608#64
  ret : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 23)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  live : t.ms = none
  context : t.regs.get .rdi = s.regs.get .rbx
  data : t.regs.get .rsi = s.regs.get .rbx + 72#64
  countPointer : t.regs.get .rdx = s.regs.get .rsp
  count : t.mem.readSize .q (t.regs.get .rdx) = 1#64

set_option maxRecDepth 8192 in
theorem BufferSite.enter_replays (site : BufferSite) {base rights s}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (buffersPlaced : RepairedUpdateAccess base rights s bufferArgs)
    (countPlaced : RepairedUpdateAccess base rights (buffers s) shortArgs)
    (callPlaced : SeedCallPlacement update base rights (callStart s) (site.offset + 18) site.delta) :
    MachineSeedPath seedDecode update base rights s (callStart s) ∧
      MachineSeedCallView seedDecode update base rights (callStart s) (site.enter s) site.delta ∧
      BufferEntry site base s (site.enter s) := by
  have prep := buffers_effect s live
  have args := singleton_count_prepared (buffers s) prep.2.1
  have regs := singleton_registers (buffers s) prep.2.1
  have jump := seedCall_replays update base rights _ _ _ (by cases site <;> decide) site.checked.2 callPlaced
  have word := preserves_countWord (callStart s) 1#64 site.delta (args.1.trans args.2.2.1.symm)
    args.2.1 args.2.2.2 callPlaced.canonical
  have retPC : (callStart s).rip + 5#64 = base + BitVec.ofNat 64 (site.offset + 23) := by
    change (shortCall (buffers s)).rip + 5#64 = _
    rw [regs.1, prep.1, pc]
    cases site <;> simp only [BufferSite.offset, BitVec.add_assoc] <;> rfl
  have targets : (callStart s).rip + 5#64 + site.delta = base + 608#64 := by
    rw [retPC]
    cases site <;> simp only [BufferSite.offset, BufferSite.delta, BitVec.add_assoc] <;> rfl
  have call := Crypto.HMACSHA256.X86_64.direct_call (callStart s) site.delta callPlaced.live callPlaced.canonical
  have rdi : (site.enter s).regs.get .rdi = (callStart s).regs.get .rdi := by
    unfold BufferSite.enter seedCall
    rw [call]
    simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  have rsi : (site.enter s).regs.get .rsi = (callStart s).regs.get .rsi := by
    unfold BufferSite.enter seedCall
    rw [call]
    simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  have sp : (callStart s).regs.get .rsp = s.regs.get .rsp := args.2.2.1.trans prep.2.2.2.1
  exact ⟨(MachineSeedPath.fragment buffersPlaced).trans (MachineSeedPath.fragment countPlaced), jump,
    ⟨jump.pc.trans targets, jump.returnWord.trans retPC, jump.stack.trans (congrArg (· - 8#64) sp), jump.live,
      rdi.trans (regs.2.1.trans prep.2.2.2.2.1), rsi.trans (regs.2.2.trans prep.2.2.2.2.2),
      word.1.trans sp, word.2⟩⟩

open Crypto.SHA512Blocks.X86_64 (Subcall authority snapshot returned CompressorResult argumentBlocks)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedReplay AuthorityFlows updateFetch matchedFragment matchedCall linkedCompressor)

private theorem buffers_observed {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) : blockObservation bufferArgs s = blockObservation bufferArgs t := by
  simp (config := {decide := true}) [bufferArgs, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, liveS, liveT,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.writeOperand, Cpu.setReg, pc]

private theorem singleton_observed {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation shortArgs s = blockObservation shortArgs t := by
  simp (config := {decide := true}) [shortArgs, storeCount, pointCount, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, liveS, liveT, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip,
    Cpu.writeOperand, Cpu.setReg, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, pc, stack]

structure BufferPlacement (site : BufferSite) (root : Val) (rights : Authority) (s : Cpu) : Prop where
  pc : s.rip = root + 176#64 + BitVec.ofNat 64 site.offset
  live : s.ms = none
  args : RepairedUpdateAccess (root + 176#64) rights s bufferArgs
  count : RepairedUpdateAccess (root + 176#64) rights (buffers s) shortArgs
  call : SeedCallPlacement update (root + 176#64) rights (callStart s) (site.offset + 18) site.delta
  core : Subcall (site.enter s) 1#64
  flow : AuthorityFlows (authority (site.enter s) (snapshot (site.enter s) 1#64)) rights

set_option maxRecDepth 8192 in
theorem BufferSite.compression_matched (site : BufferSite) {root a b s t}
    (left : BufferPlacement site root a s) (right : BufferPlacement site root b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ctx : s.regs.get .rbx = t.regs.get .rbx) :
    ∃ events, LinkedReplay root a s events (returned 1 (site.enter s)) ∧
      LinkedReplay root b t events (returned 1 (site.enter t)) ∧ events.length ≤ 10045 ∧
      CompressorResult (site.enter s) (returned 1 (site.enter s)) (argumentBlocks (snapshot (site.enter s) 1#64)) ∧
      CompressorResult (site.enter t) (returned 1 (site.enter t)) (argumentBlocks (snapshot (site.enter t) 1#64)) := by
  have sPrep := buffers_effect s left.live
  have tPrep := buffers_effect t right.live
  have pc := left.pc.trans right.pc.symm
  have argsPC := sPrep.1.trans ((congrArg (· + 7#64) pc).trans tPrep.1.symm)
  have argsSP := sPrep.2.2.2.1.trans (sp.trans tPrep.2.2.2.1.symm)
  have callSP := (singleton_count_prepared (buffers s) sPrep.2.1).2.2.1.trans
    (argsSP.trans (singleton_count_prepared (buffers t) tPrep.2.1).2.2.1.symm)
  obtain ⟨_, argsS, argsT, na⟩ := matchedFragment (updateFetch root) left.args right.args
    (buffers_observed left.live right.live pc)
  obtain ⟨_, cs, ct, nc⟩ := matchedFragment (updateFetch root) left.count right.count
    (singleton_observed sPrep.2.1 tPrep.2.1 argsPC argsSP)
  obtain ⟨_, js, jt, nj⟩ := matchedCall (updateFetch root) left.call right.call
    (by cases site <;> decide) site.checked.2 callSP
  have x := (site.enter_replays left.pc left.live left.args left.count left.call).2.2
  have y := (site.enter_replays right.pc right.live right.args right.count right.call).2.2
  have samePC := x.target.trans y.target.symm
  have sameStack := x.stack.trans ((congrArg (· - 8#64) sp).trans y.stack.symm)
  have sameData := x.data.trans ((congrArg (· + 72#64) ctx).trans y.data.symm)
  have sameContext := x.context.trans (ctx.trans y.context.symm)
  have sameCount := x.countPointer.trans (sp.trans y.countPointer.symm)
  obtain ⟨_, events, ranS, ranT, cost⟩ := left.core.publicTrace right.core
    ⟨⟨samePC, sameStack, sameData⟩, sameContext⟩ sameCount
  have target : root + 176#64 + 608#64 = root + 784#64 := by rw [BitVec.add_assoc]; rfl
  have coreS := linkedCompressor ranS (x.target.trans target) left.flow
  have coreT := linkedCompressor (samePC ▸ ranT) (y.target.trans target) right.flow
  refine ⟨_, (((argsS.append cs).append js).append coreS),
    (((argsT.append ct).append jt).append coreT), ?_, left.core.result, right.core.result⟩
  simp only [List.length_append, na, nc, nj]
  have args : bufferArgs.length + shortArgs.length + 1 + (10008 * (1#64).toNat + 32) = 10045 := by
    decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem BufferSite.saved_on_entry (site : BufferSite) {base rights s}
    (live : s.ms = none)
    (placed : SeedCallPlacement update base rights (callStart s) (site.offset + 18) site.delta)
    (r : GPR) (di : r ≠ .rdi) (si : r ≠ .rsi) (dx : r ≠ .rdx) (sp : r ≠ .rsp) :
    (site.enter s).regs.get r = s.regs.get r := by
  unfold BufferSite.enter seedCall
  rw [Crypto.HMACSHA256.X86_64.direct_call (callStart s) site.delta placed.live placed.canonical]
  simp [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne, Ne.symm sp]
  simp (config := {decide := true}) [callStart, shortCall, shortArgs, storeCount, pointCount, buffers, bufferArgs,
    step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.writeMem, Value.writeView_q, Value.trunc_q,
    Regs.get_set_ne, Ne.symm di, Ne.symm si, Ne.symm dx]

set_option maxRecDepth 8192 in
theorem BufferSite.entry_memory (site : BufferSite) {base rights s}
    (live : s.ms = none)
    (placed : SeedCallPlacement update base rights (callStart s) (site.offset + 18) site.delta) :
    (site.enter s).mem =
      (s.mem.writeSize .q (s.regs.get .rsp) 1#64).writeSize .q
        (s.regs.get .rsp - 8#64) (s.rip + 23#64) := by
  have prep := buffers_effect s live
  have count := singleton_count_prepared (buffers s) prep.2.1
  have countMemory : (callStart s).mem = s.mem.writeSize .q (s.regs.get .rsp) 1#64 := by
    change (shortCall (buffers s)).mem = _
    simp (config := {decide := true}) [shortCall, shortArgs, storeCount, pointCount,
      step, Cpu.stopped, prep.2.1, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.writeMem, Ea.addr, Ea.offset, Value.trunc_q,
      Value.writeView_q, prep.2.2.1, prep.2.2.2.1]
  have pc : (callStart s).rip + 5#64 = s.rip + 23#64 := by
    change (shortCall (buffers s)).rip + 5#64 = _
    rw [(singleton_registers (buffers s) prep.2.1).1, prep.1]
    simp only [BitVec.add_assoc]
    rfl
  have stack : (callStart s).regs.get .rsp = s.regs.get .rsp :=
    count.2.2.1.trans prep.2.2.2.1
  unfold BufferSite.enter seedCall
  rw [Crypto.HMACSHA256.X86_64.direct_call (callStart s) site.delta placed.live placed.canonical]
  simp only [Cpu.push, Cpu.setRip, Cpu.writeMem, Cpu.setReg, Size.bytes, stack, countMemory, pc]

end Crypto.SHA512Update.X86_64
