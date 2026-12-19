import Proofs.Secp256k1Sign.X86One
import Proofs.Secp256k1Sign.X86SeedWrite
import Proofs.Secp256k1Sign.Literal
import Proofs.Secp256k1Sign.X86MacCopy
import Proofs.Secp256k1Sign.X86Blocks

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open ECDH.X86_64 (parentTrace observes)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.HMACSHA256.ARM64 (writeWords)

def seedPad : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩,
   ⟨.mov .q (.mem (fromReg .rsp 184)) (.reg .rax),8⟩]

theorem pad_bytes (os) : span os 62 2 = seedPad := by cases os <;> decide +kernel

structure SeedPadded (s t : Cpu) : Prop where
  memory : (byteView t.mem) = (byteView s.mem).write64 (s.regs.get .rsp + 184#64) 0
  pc : t.rip = s.rip + 10#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

theorem pad_effect (s : Cpu) (live : s.ms = none) :
    SeedPadded s (runOps seedPad s) := by
  simp only [seedPad,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals try
    intro r ne
    have h := Ne.symm ne
  all_goals simp (config := {decide := true}) [X86.step,Cpu.stopped,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setReg,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Regs.get_set_same,Value.writeView,
    Ea.addr,Ea.offset,fromReg,Cpu.writeMem,byteView_write64,Regs.get_set_ne,BitVec.add_assoc, *]
  rfl

theorem pad_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace seedPad s = parentTrace seedPad t := by
  simp (config := {decide := true}) [seedPad,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,vs,vt,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Regs.get_set_ne,fromReg,Ea.addr,Ea.offset,sp,pc]

end Crypto.Secp256k1.Sign.X86_64
