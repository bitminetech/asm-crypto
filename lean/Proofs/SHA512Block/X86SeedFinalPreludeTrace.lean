import Proofs.SHA512Block.X86SeedZeroPublicTrace
import Proofs.SHA512Block.X86SeedFinalLength
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerEnter_tracePublic)

def markerEvents (pc context : Val) : List Event :=
  [(pc, finalMarkerCode[0]!, []), (pc + 3#64, finalMarkerCode[1]!, []),
    (pc + 6#64, finalMarkerCode[2]!, []), (pc + 10#64, finalMarkerCode[3]!, [⟨false, context + 64#64, 8⟩]),
    (pc + 14#64, finalMarkerCode[4]!, []), (pc + 18#64, finalMarkerCode[5]!, [⟨true, context + 104#64, 1⟩]),
    (pc + 23#64, finalMarkerCode[6]!, [])]

def finalMarkerCount (s : Cpu) := s.mem.readSize .q (s.regs.get .rdi + 64#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem marker_observed (s : Cpu) (live : s.ms = none) (count : finalMarkerCount s = 32#64) :
    blockObservation finalMarkerCode s = markerEvents s.rip (s.regs.get .rdi) := by
  unfold finalMarkerCount at count
  simp [blockObservation, finalMarkerCode, markerEvents, atBase, bufferIndex,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Scale.toVal, count, BitVec.add_assoc]

def oneBlockEvents (pc ctx : Val) : List Event :=
  [(pc, finalOnlyOneBlock[0]!, [⟨false, ctx + 64#64, 8⟩]),
    (pc + 4#64, finalOnlyOneBlock[1]!, []), (pc + 8#64, finalOnlyOneBlock[2]!, []),
    (pc + 12#64, finalOnlyOneBlock[3]!, [])]

theorem oneBlock_observed (s : Cpu) (live : s.ms = none) :
    blockObservation finalOnlyOneBlock s = oneBlockEvents s.rip (s.regs.get .rbx) := by
  simp [blockObservation, finalOnlyOneBlock, oneBlockEvents, atBase,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, BitVec.add_assoc]

def lengthEvents (pc ctx buffer : Val) : List Event :=
  [(pc, finalLengthCode[0]!, [⟨false, ctx + 64#64, 8⟩]),
    (pc + 4#64, finalLengthCode[1]!, []), (pc + 7#64, finalLengthCode[2]!, []),
    (pc + 11#64, finalLengthCode[3]!, []), (pc + 15#64, finalLengthCode[4]!, []),
    (pc + 18#64, finalLengthCode[5]!, []),
    (pc + 21#64, finalLengthCode[6]!, [⟨true, buffer + 112#64, 8⟩]),
    (pc + 26#64, finalLengthCode[7]!, [⟨true, buffer + 120#64, 8⟩])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem length_observed (s : Cpu) (live : s.ms = none) :
    blockObservation finalLengthCode s = lengthEvents s.rip (s.regs.get .rbx) (s.regs.get .r12) := by
  simp (config := {decide := true}) [blockObservation, finalLengthCode, lengthEvents, atBase, Flags.shiftCount,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]

private def compressArgsEvents (pc : Val) : List Event :=
  [(pc, finalCompressArgs[0]!, []), (pc + 3#64, finalCompressArgs[1]!, []),
    (pc + 6#64, finalCompressArgs[2]!, [])]

private theorem compressArgs_observed (s : Cpu) (live : s.ms = none) :
    blockObservation finalCompressArgs s = compressArgsEvents s.rip := by
  simp [blockObservation, finalCompressArgs, compressArgsEvents, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, BitVec.add_assoc]

private theorem observation_eq (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons (s.rip, i, (localAccesses s i).getD [])) (ih (step i s))

private theorem access_live {base auth s i tail} (p : FinalAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

structure SeedFinalPreludePublicMatch (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  markerPC : (finalSaved s).rip = (finalSaved t).rip
  markerContext : (finalSaved s).regs.get .rdi = (finalSaved t).regs.get .rdi
  markerCountS : finalMarkerCount (finalSaved s) = 32#64
  markerCountT : finalMarkerCount (finalSaved t) = 32#64
  zeroPC : (finalMarked s).rip = (finalMarked t).rip
  zeroBuffer : (finalMarked s).regs.get .r12 = (finalMarked t).regs.get .r12
  zeroS : SeedZeroInput (finalMarked s)
  zeroT : SeedZeroInput (finalMarked t)
  blockPC : (finalPadded s).rip = (finalPadded t).rip
  blockContext : (finalPadded s).regs.get .rbx = (finalPadded t).regs.get .rbx
  lengthPC : (finalSkipped s).rip = (finalSkipped t).rip
  lengthContext : (finalSkipped s).regs.get .rbx = (finalSkipped t).regs.get .rbx
  lengthBuffer : (finalSkipped s).regs.get .r12 = (finalSkipped t).regs.get .r12
  argsPC : (finalLength s).rip = (finalLength t).rip

set_option maxRecDepth 8192 in
theorem seedFinalPrelude_linkedReplayPublic_count {base a b s t}
    (ps : SeedFinalPreludePlacement base a s) (pt : SeedFinalPreludePlacement base b t)
    (same : SeedFinalPreludePublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (finalCallSite s) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (finalCallSite t) ∧ es.length ≤ 1664 := by
  have entry : blockObservation finalSaveCode s = blockObservation finalSaveCode t := by
    rw [observation_eq, observation_eq]
    exact callerEnter_tracePublic 8 4 same.pc same.sp (access_live ps.save) (access_live pt.save)
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched ps.save pt.save entry
  have mark : blockObservation finalMarkerCode (finalSaved s) = blockObservation finalMarkerCode (finalSaved t) := by
    rw [marker_observed _ (access_live ps.mark) same.markerCountS,
      marker_observed _ (access_live pt.mark) same.markerCountT, same.markerPC, same.markerContext]
  obtain ⟨_, markS, markT⟩ := seedReplay_matched ps.mark pt.mark mark
  obtain ⟨_, _, clearS, clearT, clearCount⟩ := zeroFinished_linkedReplayPublic_count ps.clear pt.clear same.zeroS same.zeroT same.zeroPC same.zeroBuffer
  have block : blockObservation finalOnlyOneBlock (finalPadded s) = blockObservation finalOnlyOneBlock (finalPadded t) := by
    rw [oneBlock_observed _ (access_live ps.skip), oneBlock_observed _ (access_live pt.skip), same.blockPC, same.blockContext]
  obtain ⟨_, blockS, blockT⟩ := seedReplay_matched ps.skip pt.skip block
  have len : blockObservation finalLengthCode (finalSkipped s) = blockObservation finalLengthCode (finalSkipped t) := by
    rw [length_observed _ (access_live ps.length), length_observed _ (access_live pt.length),
      same.lengthPC, same.lengthContext, same.lengthBuffer]
  obtain ⟨_, lenS, lenT⟩ := seedReplay_matched ps.length pt.length len
  have args : blockObservation finalCompressArgs (finalLength s) = blockObservation finalCompressArgs (finalLength t) := by
    rw [compressArgs_observed _ (access_live ps.arguments), compressArgs_observed _ (access_live pt.arguments), same.argsPC]
  obtain ⟨_, argsS, argsT⟩ := seedReplay_matched ps.arguments pt.arguments args
  refine ⟨_, _, seedReplay_append saveS (seedReplay_append markS (seedReplay_append clearS
    (seedReplay_append blockS (seedReplay_append lenS argsS)))),
    seedReplay_append saveT (seedReplay_append markT (seedReplay_append clearT
    (seedReplay_append blockT (seedReplay_append lenT argsT)))), ?_⟩
  have budget : finalSaveCode.length + finalMarkerCode.length + finalOnlyOneBlock.length +
    finalLengthCode.length + finalCompressArgs.length ≤ 128 := by decide +kernel
  simp only [List.length_append, saveS.event_count, markS.event_count, blockS.event_count,
    lenS.event_count, argsS.event_count]
  omega

set_option maxRecDepth 8192 in
theorem seedFinalPrelude_linkedReplayPublic {base a b s t}
    (ps : SeedFinalPreludePlacement base a s) (pt : SeedFinalPreludePlacement base b t)
    (same : SeedFinalPreludePublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (finalCallSite s) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (finalCallSite t) := by
  obtain ⟨code, es, a', b', _⟩ := seedFinalPrelude_linkedReplayPublic_count ps pt same
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
