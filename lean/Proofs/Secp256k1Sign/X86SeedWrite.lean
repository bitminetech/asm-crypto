import Proofs.Secp256k1Sign.X86Low
import Proofs.Secp256k1Sign.Serialize

namespace Crypto.Secp256k1.Sign.X86_64.SeedWrite
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Secp256k1.PublicKey.ARM64 (outputWord)
open ECDH.X86_64 (parentTrace trace_append observes swap_quad_effect)

set_option maxRecDepth 23000
set_option maxHeartbeats 4500000

def emitWord (r : GPR) (off width : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg r), 3⟩, ⟨.bswap .q .rax, 3⟩,
   ⟨.mov .q (.mem (fromReg .rsp (BitVec.ofNat 64 off))) (.reg .rax), width⟩]

def emit : List Instr :=
  ((emitWord .r11 153 8 ++ emitWord .r10 161 8) ++ emitWord .r9 169 8) ++ emitWord .r8 177 8

theorem emit_bytes (os) : span os 64 12 = emit := by cases os <;> decide +kernel

theorem emit_word_effect (s : Cpu) (r : GPR) (off width : Nat) (live : s.ms = none) :
    runOps (emitWord r off width) s =
      { s with
        regs := s.regs.set .rax (Value.bswap .q (s.regs.get r))
        mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 off) (Value.bswap .q (s.regs.get r))
        rip := s.rip + BitVec.ofNat 64 (6 + width) } := by
  simp only [emitWord, runOps, List.foldl_cons, List.foldl_nil]
  rw [show (⟨.mov .q (.reg .rax) (.reg r), 3⟩ : Instr) = Crypto.Poly1305.X86_64.move .rax r from rfl,
    Crypto.Poly1305.X86_64.move_effect _ _ _ live]
  have midLive : ({s with regs := s.regs.set .rax (s.regs.get r), rip := s.rip + 3#64} : Cpu).ms = none := live
  rw [swap_quad_effect _ _ _ midLive]
  simp only [Regs.get_set_same, Regs.set_set_same]
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, Regs.get_set_ne, BitVec.ofNat_add, BitVec.add_assoc]


def target (s : Cpu) := s.regs.get .rsp + 153#64

structure Written (s t : Cpu) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (target s) (outputWord (limbs s)) 4
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + 56#64

theorem emit_effect (s : Cpu) (live : s.ms = none) :
    Written s (runOps (emit) s) := by
  simp only [emit, execute_append, emit_word_effect, live]
  refine ⟨?_,?_,?_,?_⟩
  all_goals try
    intro r h
    simp only [Regs.get_set_ne _ _ _ _ h.symm]
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,limbs,
    byteView_write64,reverse_word,writeWords,outputWord,target,BitVec.add_assoc]

theorem emit_output (s : Cpu) (live : s.ms = none) :
    Emitted (byteView s.mem) (byteView (runOps (emit) s).mem) (target s) (limbs s) := by
  rw [(emit_effect s live).memory]
  exact emitted_words _ _ _

theorem emit_public {s t : Cpu} (pc : s.rip = t.rip)
    (addr : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (emit) s = parentTrace (emit) t := by
  simp (config := {decide := true}) [emit,emitWord,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
    X86.step,Cpu.stopped,liveS,liveT,
    Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,pc,addr]

end Crypto.Secp256k1.Sign.X86_64.SeedWrite
