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

def storeOne : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 936)) (.imm 1),12⟩,
   ⟨.mov .q (.mem (fromReg .rsp 944)) (.imm 0),12⟩,
   ⟨.mov .q (.mem (fromReg .rsp 952)) (.imm 0),12⟩,
   ⟨.mov .q (.mem (fromReg .rsp 960)) (.imm 0),12⟩]

theorem one_bytes (os) : span os 84 4 = storeOne := by cases os <;> decide +kernel

structure OneReady (s t : Cpu) : Prop where
  memory : (byteView t.mem) = putOne (byteView s.mem) (s.regs.get .rsp)
  pc : t.rip = s.rip + 48#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  regs : t.regs = s.regs

theorem one_effect (s : Cpu) (live : s.ms = none) :
    OneReady s (runOps storeOne s) := by
  simp only [storeOne,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals simp (config := {decide := true}) [putOne,oneWord,writeWords,X86.step,Cpu.stopped,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Ea.addr,Ea.offset,fromReg,Cpu.writeMem,
    byteView_write64,BitVec.add_assoc,live]

theorem one_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace storeOne s = parentTrace storeOne t := by
  simp (config := {decide := true}) [storeOne,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,vs,vt,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,sp,pc]

end Crypto.Secp256k1.Sign.X86_64
