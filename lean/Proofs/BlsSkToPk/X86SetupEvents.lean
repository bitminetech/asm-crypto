import Proofs.BlsSkToPk.X86Staging
import Proofs.BlsSkToPk.X86CopyPermissions

namespace Crypto.BlsSkToPk.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses leaWord)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

theorem generatorSetup_grants (a : Authority) (s : Cpu) : DataGrants a generatorSetup s := by
  rw [generator_setup_bytes]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem generatorSetup_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace generatorSetup s = parentTrace generatorSetup t := by
  simp (config := {decide := true}) [generator_setup_bytes,parentTrace,observes_eq,leaWord,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses]

theorem oneSetup_grants (a : Authority) (s : Cpu) : DataGrants a oneSetup s := by
  rw [one_setup_bytes]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem oneSetup_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace oneSetup s = parentTrace oneSetup t := by
  simp (config := {decide := true}) [one_setup_bytes,parentTrace,observes_eq,leaWord,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses]

theorem mulArgs_grants (a : Authority) (s : Cpu) : DataGrants a mulArgs s := by
  rw [mulArgs_bytes]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem mulArgs_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace mulArgs s = parentTrace mulArgs t := by
  simp (config := {decide := true}) [mulArgs_bytes,parentTrace,observes_eq,leaWord,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses]

theorem compressArgs_grants (a : Authority) (s : Cpu) : DataGrants a compressArgs s := by
  rw [compressArgs_bytes]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem compressArgs_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace compressArgs s = parentTrace compressArgs t := by
  simp (config := {decide := true}) [compressArgs_bytes,parentTrace,observes_eq,leaWord,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses]

theorem success_grants (a : Authority) (s : Cpu) : DataGrants a success s := by
  rw [success_bytes]
  exact ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem success_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace success s = parentTrace success t := by
  simp (config := {decide := true}) [success_bytes,parentTrace,observes_eq,leaWord,step,Op.lockIllegal,
    Operand.locked,Cpu.stopped,ls,lt,Cpu.setReg,Cpu.setRip,pc,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

end Crypto.BlsSkToPk.X86_64
