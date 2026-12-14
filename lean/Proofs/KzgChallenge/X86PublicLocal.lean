import Proofs.KzgChallenge.X86Prepare
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.Kzg.Challenge.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses frame_prologue_events entered_frame_pc
  entered_frame_stack entered_frame_register)
open Crypto.X86_64 (dataAccesses operandAccess)

set_option maxHeartbeats 2400000

theorem guard_public (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (target : s.regs.get .rdx = t.regs.get .rdx) :
    rangeEvents Qualified.guardCode s = rangeEvents Qualified.guardCode t := by
  simp only [Qualified.guardCode, rangeEvents]
  rw [Qualified.compare _ sl, Qualified.compare _ tl]
  simp [localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, pc, target]

theorem metadata_public (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (target : s.regs.get .rdx = t.regs.get .rdx) :
    rangeEvents metadataCode s = rangeEvents metadataCode t := by
  simp only [metadataCode, rangeEvents]
  simp (disch := first | exact sl | exact tl) only [move_q, lea_q, store_imm_q]
  simp (config := {decide := true}) [localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset,
    Regs.get_set_ne, Regs.get_set_same, pc, target]

theorem domain_public (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (target : s.regs.get .r13 = t.regs.get .r13) :
    rangeEvents domainCode s = rangeEvents domainCode t := by
  simp only [domainCode, rangeEvents]
  simp (disch := first | exact sl | exact tl) only [load_rip_q, store_imm_q, store_reg_q, move_imm_q]
  simp (config := {decide := true}) [localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset,
    Regs.get_set_ne, Regs.get_set_same, pc, target]

theorem blob_arguments_public (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none) (pc : s.rip = t.rip) :
    rangeEvents blobArguments s = rangeEvents blobArguments t := by
  simp only [blobArguments, rangeEvents]
  simp (disch := first | exact sl | exact tl) only [lea_q, move_q]
  simp [localAccesses, dataAccesses, operandAccess, pc]

theorem commitment_arguments_public (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none) (pc : s.rip = t.rip) :
    rangeEvents commitmentArguments s = rangeEvents commitmentArguments t := by
  simp only [commitmentArguments, rangeEvents]
  simp (disch := first | exact sl | exact tl) only [move_q]
  simp [localAccesses, dataAccesses, operandAccess, pc]

theorem callee_arguments_public (r : GPR) (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) : rangeEvents (calleeArguments r) s = rangeEvents (calleeArguments r) t := by
  simp only [calleeArguments, rangeEvents]
  simp (disch := first | exact sl | exact tl) only [move_q]
  simp [localAccesses, dataAccesses, operandAccess, pc]

theorem digest_arguments_public (s t : Cpu) (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) : rangeEvents digestArguments s = rangeEvents digestArguments t := by
  simp only [digestArguments, rangeEvents]
  simp (disch := first | exact sl | exact tl) only [move_q]
  simp [localAccesses, dataAccesses, operandAccess, pc]

end Crypto.Kzg.Challenge.X86_64
