import Proofs.Secp256k1Sign.X86CopyStartCode
import Proofs.Secp256k1Sign.X86ChoiceReplay

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

structure CopyStarted (s t : Cpu) : Prop where
  cursor : t.regs.get .rcx = Copy.offset 0
  pc : t.rip = s.rip + 2#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  saved : ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r

theorem copy_start_effect (s : Cpu) (live : s.ms = none) : CopyStarted s (runOps copyStart s) := by
  simp only [copyStart,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals try
    intro r ne
    have a := ne.symm
  all_goals simp (config := {decide := true}) [X86.step,Cpu.stopped,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Value.writeView,Value.trunc,
    Size.mask,Copy.offset,Regs.get_set_ne,Regs.get_set_same, *]

theorem copy_start_public {s t : Cpu} (pc : s.rip = t.rip) :
    parentTrace copyStart s = parentTrace copyStart t := by
  simp [copyStart,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    pc]

theorem copy_start_replay {os base s a} (pc : s.rip = base + 0x782#64)
    (code : BoundCode os base a s) (live : s.ms = none) :
    LinkedReplay (family os base) a s (parentTrace copyStart s) (runOps copyStart s) :=
  fragment_replay (copy_start_checked os) pc code.loaded code.rights
    ⟨⟨[],rfl,by simp⟩,trivial⟩ (copy_start_effect s live).live

end Crypto.Secp256k1.Sign.X86_64
