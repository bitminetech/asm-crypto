import Proofs.Secp256k1Sign.SeedBytes
import Proofs.Secp256k1Sign.X86Blocks

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open ECDH.X86_64 (parentTrace observes)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def copyKey : List Instr :=
  let d : Val := 121
  [⟨.mov .q (.reg .rax) (.mem (fromReg .r12 0)),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 0#64))) (.reg .rax),5⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r12 8)),5⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 8#64))) (.reg .rax),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r12 16)),5⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 16#64))) (.reg .rax),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .r12 24)),5⟩,
   ⟨.mov .q (.mem (fromReg .rsp (d + 24#64))) (.reg .rax),8⟩]

theorem key_copy_bytes (os) : span os 76 8 = copyKey := by cases os <;> decide +kernel

structure KeyCopied (s t : Cpu) : Prop where
  memory : (byteView t.mem) = stream32 (byteView s.mem) (s.regs.get .r12) (s.regs.get .rsp + 121#64) 4
  pc : t.rip = s.rip + 48#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

theorem key_copy_effect (s : Cpu) (live : s.ms = none) :
    KeyCopied s (runOps copyKey s) := by
  simp only [copyKey,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals try
    intro r a
    have na := Ne.symm a
  all_goals simp (config := {decide := true}) [X86.step,Cpu.stopped,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,Regs.get_set_same,Regs.set_set_same,Ea.addr,Ea.offset,
    fromReg,Cpu.readMem,Cpu.writeMem,stream32,byteView_write64,byteView_read64,BitVec.add_assoc, *]

theorem key_copy_public {s t : Cpu} (pc : s.rip = t.rip)
    (key : s.regs.get .r12 = t.regs.get .r12)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace copyKey s = parentTrace copyKey t := by
  simp (config := {decide := true}) [copyKey,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,vs,vt,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,Regs.get_set_same,sp,pc,key]

end Crypto.Secp256k1.Sign.X86_64
