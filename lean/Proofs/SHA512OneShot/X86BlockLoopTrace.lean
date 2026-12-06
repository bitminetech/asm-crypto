import Proofs.SHA512OneShot.X86BlockLoopResult
import Proofs.SHA512Block.X86CompressionPublicTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.SHA512Block.X86_64
open Crypto.Reference.SHA512Block (Block)

set_option maxRecDepth 8192 in
private theorem blockStop_observed {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    blockObservation blockLoopEndCode s = blockObservation blockLoopEndCode t := by
  let next : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm (-128#64)), 4⟩
  let dec : Instr := ⟨.un .dec .q (.mem blockCountSlot), 8⟩
  have advance (u : Cpu) (live : u.ms = none) :
      (step next u).rip = u.rip + 4#64 ∧ (step next u).regs.get .rsp = u.regs.get .rsp ∧ (step next u).ms = none := by
    rw [show step next u = advanceSource u from advanceSource_effect u live]
    simp [advanceSource, live, Regs.get_set_ne]
  have after (u : Cpu) (live : u.ms = none) : (step dec u).rip = u.rip + 8#64 := by
    simp [dec, blockCountSlot, Operand.isMem, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Cpu.setFlags, Cpu.setRip]
  have as_ := advance s ls
  have at_ := advance t lt
  have access (u : Cpu) : (localAccesses u dec).getD [] =
      [⟨false, u.regs.get .rsp + 640#64, 8⟩, ⟨true, u.regs.get .rsp + 640#64, 8⟩] := by
    simp [dec, blockCountSlot, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  change ([(s.rip, next, []), ((step next s).rip, dec, (localAccesses (step next s) dec).getD []),
      ((step dec (step next s)).rip, _, [])] : List Event) =
    [(t.rip, next, []), ((step next t).rip, dec, (localAccesses (step next t) dec).getD []),
      ((step dec (step next t)).rip, _, [])]
  rw [access, access, after _ as_.2.2, after _ at_.2.2, as_.1, at_.1, as_.2.1, at_.2.1, pc, sp]

structure LoopBlockPlacement (base : Val) (authority : Authority) (s : Cpu) where
  setup : FragmentPlacement base authority s loopSetup
  core : CompressionPlacement base authority (preparedBlock s)
  latch : FragmentPlacement base authority (compressorDigest (preparedBlock s)) blockLoopEndCode

private theorem setup_observed (s : Cpu) :
    blockObservation loopSetup s = [(s.rip, ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩, [])] := rfl

set_option maxRecDepth 8192 in
theorem runBlock_tracePublic {base a b s t} (left right : Block)
    (ps : LoopBlockPlacement base a s) (pt : LoopBlockPlacement base b t)
    (ls : BlockOperand s left) (rt : BlockOperand t right) (same : CompressionPublicMatch s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (remaining : Val)
    (countS : s.mem.readSize .q (frameCount s) = remaining + 1#64)
    (countT : t.mem.readSize .q (frameCount t) = remaining + 1#64) :
    ∃ code events,
      BlockReplay base a s code events (runBlock s) ∧ BlockReplay base b t code events (runBlock t) ∧
      CompressionPublicMatch (runBlock s) (runBlock t) ∧ events.length ≤ 10008 := by
  have setupMatch : blockObservation loopSetup s = blockObservation loopSetup t := by
    rw [setup_observed, setup_observed, same.unpack.pc]
  obtain ⟨_, startS, startT⟩ := blockReplay_matched ps.setup pt.setup setupMatch
  have setupSame : CompressionPublicMatch (preparedBlock s) (preparedBlock t) := by
    rw [setup_effect s liveS, setup_effect t liveT]
    refine ⟨⟨congrArg (· + 2#64) same.unpack.pc, ?_, ?_⟩, ?_⟩
    · simpa [Regs.get_set_ne] using same.unpack.stack
    · simpa [Regs.get_set_ne] using same.unpack.source
    · simpa [hashAddress, Regs.get_set_ne] using same.hash
  obtain ⟨_, _, coreS, coreT, coreCount⟩ := compressor_linkedReplayPublic_count ps.core pt.core
    ls.compressor rt.compressor setupSame
  have bodyS := compressorDigest_progress _ ls.compressor
  have bodyT := compressorDigest_progress _ rt.compressor
  have latchPC := bodyS.pc.trans ((congrArg (· + 1058#64) setupSame.unpack.pc).trans bodyT.pc.symm)
  have latchSP := bodyS.stack.trans (setupSame.unpack.stack.trans bodyT.stack.symm)
  obtain ⟨_, lastS, lastT⟩ := blockReplay_matched ps.latch pt.latch
    (blockStop_observed latchPC latchSP bodyS.live bodyT.live)
  have outputS := runBlock_hash s left ls remaining liveS countS
  have outputT := runBlock_hash t right rt remaining liveT countT
  have publicMatch : CompressionPublicMatch (runBlock s) (runBlock t) :=
    ⟨⟨outputS.cursor.trans ((congrArg (· + _) same.unpack.pc).trans outputT.cursor.symm),
      outputS.stack.trans (same.unpack.stack.trans outputT.stack.symm),
      outputS.source.trans ((congrArg (· + 128#64) same.unpack.source).trans outputT.source.symm)⟩,
      outputS.context.trans (same.hash.trans outputT.context.symm)⟩
  refine ⟨_, _, (startS.append coreS).append lastS, (startT.append coreT).append lastT, publicMatch, ?_⟩
  simp only [List.length_append, startS.event_count, lastS.event_count]
  have short : loopSetup.length + blockLoopEndCode.length ≤ 8 := by decide +kernel
  omega

def LoopPlacement (base : Val) (authority : Authority) : Nat → Cpu → Type
  | 0, _ => Unit
  | n + 1, s => LoopBlockPlacement base authority s × LoopPlacement base authority n (runBlock s)

set_option maxRecDepth 8192 in
theorem runBlocks_tracePublic {base a b s t} (left right : List Block) (lengths : left.length = right.length)
    (ps : LoopPlacement base a left.length s) (pt : LoopPlacement base b right.length t)
    (ls : LoopInputs left s) (rt : LoopInputs right t) (same : CompressionPublicMatch s t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (countS : s.mem.readSize .q (frameCount s) = BitVec.ofNat 64 left.length)
    (countT : t.mem.readSize .q (frameCount t) = BitVec.ofNat 64 right.length) :
    ∃ code events,
      BlockReplay base a s code events (runBlocks left.length s) ∧
      BlockReplay base b t code events (runBlocks right.length t) ∧
      CompressionPublicMatch (runBlocks left.length s) (runBlocks right.length t) ∧
      events.length ≤ 10008 * left.length := by
  induction left generalizing right s t with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp lengths.symm
    subst right
    rw [List.length_nil, runBlocks_zero, runBlocks_zero]
    exact ⟨[], [], .nil _, .nil _, same, by simp⟩
  | cons l left ih =>
    cases right with
    | nil => simp at lengths
    | cons r right =>
      have lengths' : left.length = right.length := by simpa using lengths
      let rem := BitVec.ofNat 64 left.length
      have countLS : s.mem.readSize .q (frameCount s) = rem + 1#64 := by
        simpa only [rem, List.length_cons, BitVec.ofNat_add] using countS
      have countRT : t.mem.readSize .q (frameCount t) = rem + 1#64 := by
        simpa only [rem, List.length_cons, BitVec.ofNat_add, lengths'.symm] using countT
      obtain ⟨headS, tailS⟩ := ls
      obtain ⟨headT, tailT⟩ := rt
      obtain ⟨_, _, oneS, oneT, next, stepCost⟩ := runBlock_tracePublic l r ps.1 pt.1 headS headT same
        liveS liveT rem countLS countRT
      have outS := runBlock_hash s l headS rem liveS countLS
      have outT := runBlock_hash t r headT rem liveT countRT
      have nextCountT : (runBlock t).mem.readSize .q (frameCount (runBlock t)) = BitVec.ofNat 64 right.length := by
        rw [← lengths']
        exact outT.count
      obtain ⟨_, _, restS, restT, done, tailCost⟩ := ih right lengths' ps.2 pt.2 tailS tailT
        next outS.live outT.live outS.count nextCountT
      rw [List.length_cons, List.length_cons, runBlocks_succ, runBlocks_succ]
      refine ⟨_, _, oneS.append restS, oneT.append restT, done, ?_⟩
      simp only [List.length_cons, List.length_append]
      omega

end Crypto.SHA512OneShot.X86_64
