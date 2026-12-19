import Proofs.Secp256k1Sign.SeedHeader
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

def initHeader : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 0)) (.imm 56),8⟩,
   ⟨.mov .q (.mem (fromReg .rsp 8)) (.imm 24),9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 16)) (.imm 32),9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 24)) (.imm 0),9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 32)) (.imm 0),9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 40)) (.imm 0),9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 48)) (.imm 0),9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 64)) (.imm 128),9⟩,
   ⟨.mov .q (.mem (fromReg .rsp 72)) (.imm 24),9⟩,
   ⟨.mov .q (.reg .rax) (.imm 0x0101010101010101),10⟩,
   ⟨.mov .q (.mem (fromReg .rsp 88)) (.reg .rax),5⟩,
   ⟨.mov .q (.mem (fromReg .rsp 96)) (.reg .rax),5⟩,
   ⟨.mov .q (.mem (fromReg .rsp 104)) (.reg .rax),5⟩,
   ⟨.mov .q (.mem (fromReg .rsp 112)) (.reg .rax),5⟩,
   ⟨.mov .b (.mem (fromReg .rsp 120)) (.imm 0),5⟩]

theorem init_header_bytes (os) : span os 122 15 = initHeader := by cases os <;> decide +kernel

structure HeaderInitialized (s t : Cpu) : Prop where
  memory : (byteView t.mem) = seedHeader (byteView s.mem) (s.regs.get .rsp) true
  pc : t.rip = s.rip + 115#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r

private theorem byte_zero (m : Mem) (p : Val) :
    byteView (m.writeSize .b p (Value.trunc .b 0#64)) = (byteView m).write8 p 0 := by
  simp [Mem.writeSize,Mem.writeN,Value.trunc,Size.bytes,Size.mask,Crypto.X86_64.byteView_write]

theorem init_header_effect (s : Cpu) (live : s.ms = none) :
    HeaderInitialized s (runOps initHeader s) := by
  simp only [initHeader,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals try
    intro r ne
    have h := Ne.symm ne
  all_goals simp (config := {decide := true}) [seedHeader,keyHeader,msgHeader,repeatWord,writeWords,X86.step,Cpu.stopped,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,Regs.get_set_same,
    Ea.addr,Ea.offset,fromReg,Cpu.writeMem,byte_zero,byteView_write64,BitVec.add_assoc, *]

theorem init_header_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace initHeader s = parentTrace initHeader t := by
  simp (config := {decide := true}) [initHeader,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,vs,vt,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,sp,pc]

end Crypto.Secp256k1.Sign.X86_64
