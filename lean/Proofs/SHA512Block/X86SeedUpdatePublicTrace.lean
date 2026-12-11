import Proofs.SHA512Block.X86SeedUpdate
import Proofs.SHA512Block.X86SeedCopyPublicTrace
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Ed25519.PublicKey.X86_64 (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic)

private theorem observation_eq (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons (s.rip, i, (Crypto.BlsFpNeg.X86_64.localAccesses s i).getD [])) (ih (step i s))

private def noPartialEvents (pc : Val) : List Event :=
  [(pc, updateNoPartialCode[0]!, []), (pc + 3#64, updateNoPartialCode[1]!, [])]

private def noBlocksEvents (pc : Val) : List Event :=
  [(pc, updateNoBlocksCode[0]!, []), (pc + 3#64, updateNoBlocksCode[1]!, []),
    (pc + 7#64, updateNoBlocksCode[2]!, [])]

private def copyArgsEvents (pc : Val) : List Event :=
  [(pc, updateCopyArgsCode[0]!, []), (pc + 3#64, updateCopyArgsCode[1]!, []),
    (pc + 7#64, updateCopyArgsCode[2]!, [])]

private theorem noPartial_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateNoPartialCode s = noPartialEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateNoPartialCode, noPartialEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]

private theorem noBlocks_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateNoBlocksCode s = noBlocksEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateNoBlocksCode, noBlocksEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, BitVec.add_assoc]

private theorem copyArgs_observed (s : Cpu) (live : s.ms = none) :
    blockObservation updateCopyArgsCode s = copyArgsEvents s.rip := by
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    blockObservation, updateCopyArgsCode, copyArgsEvents, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, BitVec.add_assoc]

theorem updateReturn_observed {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    blockObservation updateRestoreCode s = blockObservation updateRestoreCode t := by
  let zero : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩
  have after (u : Cpu) (live : u.ms = none) : (step zero u).rip = u.rip + 5#64 ∧
      (step zero u).regs.get .rsp = u.regs.get .rsp ∧ (step zero u).ms = none := by
    simp [zero, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  have os := after s ls
  have ot := after t lt
  change (_, zero, []) :: blockObservation _ (step zero s) = (_, zero, []) :: blockObservation _ (step zero t)
  rw [observation_eq, observation_eq, pc]
  congr 1
  exact callerReturn_tracePublic 8 4 (os.1.trans ((congrArg (· + 5#64) pc).trans ot.1.symm))
    (os.2.1.trans (sp.trans ot.2.1.symm)) os.2.2 ot.2.2

structure SeedUpdatePublicMatch (s t : Cpu) : Prop where
  liveS : s.ms = none
  liveT : t.ms = none
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  savedPC : (updateSaved s).rip = (updateSaved t).rip
  state : (updateSaved s).regs.get .rdi = (updateSaved t).regs.get .rdi
  descriptor : (updateSaved s).regs.get .rsi = (updateSaved t).regs.get .rsi
  partialPC : (updateDescriptor s).rip = (updateDescriptor t).rip
  blocksPC : (updateSkippedPartial s).rip = (updateSkippedPartial t).rip
  argsPC : (updateSkippedBlocks s).rip = (updateSkippedBlocks t).rip
  copy : SeedCopyPublicMatch (updateCopyStart s) (updateCopyStart t)
  restorePC : (updateCopied s).rip = (updateCopied t).rip
  restoreStack : (updateCopied s).regs.get .rsp = (updateCopied t).regs.get .rsp

private theorem access_live {base auth s i tail} (p : UpdateAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

set_option maxRecDepth 8192 in
theorem seedUpdate_linkedReplayPublic_count {base a b s t}
    (ps : SeedUpdatePlacement base a s) (pt : SeedUpdatePlacement base b t)
    (is : SeedCopyInput (updateCopyStart s)) (it : SeedCopyInput (updateCopyStart t))
    (same : SeedUpdatePublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (updateReturned s) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (updateReturned t) ∧ es.length ≤ 656 := by
  have save : blockObservation updateSaveCode s = blockObservation updateSaveCode t := by
    rw [observation_eq, observation_eq]
    exact callerEnter_tracePublic 8 4 same.pc same.stack same.liveS same.liveT
  obtain ⟨_, saveS, saveT⟩ := seedReplay_matched ps.save pt.save save
  obtain ⟨_, descS, descT⟩ := seedReplay_matched ps.descriptor pt.descriptor
    (updateDescriptor_observedMatch (access_live ps.descriptor) (access_live pt.descriptor)
      same.savedPC same.state same.descriptor)
  have skipPartial : blockObservation updateNoPartialCode (updateDescriptor s) =
      blockObservation updateNoPartialCode (updateDescriptor t) := by
    rw [noPartial_observed _ (access_live ps.noPartial), noPartial_observed _ (access_live pt.noPartial), same.partialPC]
  obtain ⟨_, partS, partT⟩ := seedReplay_matched ps.noPartial pt.noPartial skipPartial
  have blocks : blockObservation updateNoBlocksCode (updateSkippedPartial s) =
      blockObservation updateNoBlocksCode (updateSkippedPartial t) := by
    rw [noBlocks_observed _ (access_live ps.noBlocks), noBlocks_observed _ (access_live pt.noBlocks), same.blocksPC]
  obtain ⟨_, blockS, blockT⟩ := seedReplay_matched ps.noBlocks pt.noBlocks blocks
  have args : blockObservation updateCopyArgsCode (updateSkippedBlocks s) =
      blockObservation updateCopyArgsCode (updateSkippedBlocks t) := by
    rw [copyArgs_observed _ (access_live ps.copyArgs), copyArgs_observed _ (access_live pt.copyArgs), same.argsPC]
  obtain ⟨_, argS, argT⟩ := seedReplay_matched ps.copyArgs pt.copyArgs args
  obtain ⟨_, _, copyS, copyT, copyCount⟩ := seedCopyDone_linkedReplayPublic_count ps.copyBytes pt.copyBytes is it same.copy
  obtain ⟨_, retS, retT⟩ := seedReplay_matched ps.ret pt.ret
    (updateReturn_observed same.restorePC same.restoreStack (access_live ps.ret) (access_live pt.ret))
  refine ⟨_, _, seedReplay_append saveS (seedReplay_append descS (seedReplay_append partS
    (seedReplay_append blockS (seedReplay_append argS (seedReplay_append copyS retS))))),
    seedReplay_append saveT (seedReplay_append descT (seedReplay_append partT
      (seedReplay_append blockT (seedReplay_append argT (seedReplay_append copyT retT))))), ?_⟩
  have budget : updateSaveCode.length + updateDescriptorCode.length + updateNoPartialCode.length +
      updateNoBlocksCode.length + updateCopyArgsCode.length + updateRestoreCode.length ≤ 128 := by decide +kernel
  simp only [List.length_append, saveS.event_count, descS.event_count, partS.event_count, blockS.event_count,
    argS.event_count, retS.event_count]
  omega

set_option maxRecDepth 8192 in
theorem seedUpdate_linkedReplayPublic {base a b s t}
    (ps : SeedUpdatePlacement base a s) (pt : SeedUpdatePlacement base b t)
    (is : SeedCopyInput (updateCopyStart s)) (it : SeedCopyInput (updateCopyStart t))
    (same : SeedUpdatePublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (updateReturned s) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (updateReturned t) := by
  obtain ⟨code, es, a', b', _⟩ := seedUpdate_linkedReplayPublic_count ps pt is it same
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
