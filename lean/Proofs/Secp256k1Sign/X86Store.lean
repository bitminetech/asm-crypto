import Proofs.Secp256k1Sign.X86Low
import Proofs.Secp256k1Sign.X86Blocks
import Proofs.P256ModPow.WordBits

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModPow (limbAt)
open ECDH.X86_64 (parentTrace trace_append observes swap_quad_effect)

set_option maxRecDepth 23000
set_option maxHeartbeats 4500000

def storeWords (off : Val) : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp off)) (.reg .r8),8⟩,
   ⟨.mov .q (.mem (fromReg .rsp (off + 8#64))) (.reg .r9),8⟩,
   ⟨.mov .q (.mem (fromReg .rsp (off + 16#64))) (.reg .r10),8⟩,
   ⟨.mov .q (.mem (fromReg .rsp (off + 24#64))) (.reg .r11),8⟩]

theorem store_bytes (os) :
    span os 34 4 = storeWords 424 ∧
    span os 58 4 = storeWords 456 ∧
    span os 256 4 = storeWords 488 ∧
    span os 289 4 = storeWords 776 ∧
    span os 338 8 = fetchWords 808 ++ storeWords 744 := by
  cases os <;> decide +kernel

structure Staged (off : Val) (s t : Cpu) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rsp + off) (limbAt (limbs s)) 4
  pc : t.rip = s.rip + 32#64
  live : t.ms = none
  saved : t.regs = s.regs

theorem store_effect (off : Val) (s : Cpu) (live : s.ms = none) :
    Staged off s (runOps (storeWords off) s) := by
  simp only [runOps,storeWords,List.foldl_cons,List.foldl_nil]
  constructor <;> simp [X86.step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setRip,fromReg,Ea.addr,Ea.offset,
    Value.trunc_q,limbAt,limbs,writeWords,byteView_write64,BitVec.add_assoc]

theorem store_public (off : Val) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace (storeWords off) s = parentTrace (storeWords off) t := by
  simp [storeWords,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    X86.step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,vs,vt,Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,fromReg,
    Ea.addr,Ea.offset,sp,pc]

end Crypto.Secp256k1.Sign.X86_64
