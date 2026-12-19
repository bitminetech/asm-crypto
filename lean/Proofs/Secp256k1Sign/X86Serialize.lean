import Proofs.Secp256k1Sign.X86Low
import Proofs.Secp256k1Sign.Serialize

namespace Crypto.Secp256k1.Sign.X86_64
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
   ⟨.mov .q (.mem (fromReg .r14 (BitVec.ofNat 64 off))) (.reg .rax), width⟩]

def emit (second : Bool) : List Instr :=
  let off := if second then 32 else 0
  ((emitWord .r11 off (if second then 4 else 3) ++ emitWord .r10 (off + 8) 4) ++
    emitWord .r9 (off + 16) 4) ++ emitWord .r8 (off + 24) 4

theorem emit_bytes (os) :
    span os 385 12 = emit false ∧ span os 420 12 = emit true := by cases os <;> decide +kernel

theorem emit_word_effect (s : Cpu) (r : GPR) (off width : Nat) (live : s.ms = none) :
    runOps (emitWord r off width) s =
      { s with
        regs := s.regs.set .rax (Value.bswap .q (s.regs.get r))
        mem := s.mem.writeSize .q (s.regs.get .r14 + BitVec.ofNat 64 off) (Value.bswap .q (s.regs.get r))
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


def target (second : Bool) (s : Cpu) :=
  if second then s.regs.get .r14 + 32#64 else s.regs.get .r14

structure Written (second : Bool) (s t : Cpu) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (target second s) (outputWord (limbs s)) 4
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + (if second then 40#64 else 39#64)

theorem emit_effect (second : Bool) (s : Cpu) (live : s.ms = none) :
    Written second s (runOps (emit second) s) := by
  simp only [emit, execute_append, emit_word_effect, live]
  cases second <;> refine ⟨?_,?_,?_,?_⟩
  all_goals try
    intro r h
    simp only [Regs.get_set_ne _ _ _ _ h.symm]
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,limbs,
    byteView_write64,reverse_word,writeWords,outputWord,target,BitVec.add_assoc]

theorem emit_output (second : Bool) (s : Cpu) (live : s.ms = none) :
    Emitted (byteView s.mem) (byteView (runOps (emit second) s).mem) (target second s) (limbs s) := by
  rw [(emit_effect second s live).memory]
  exact emitted_words _ _ _

theorem emit_public (second : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (addr : s.regs.get .r14 = t.regs.get .r14) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (emit second) s = parentTrace (emit second) t := by
  simp (config := {decide := true}) [emit,emitWord,parentTrace,observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
    X86.step,Cpu.stopped,liveS,liveT,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
    Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,Regs.get_set_ne,pc,addr]

end Crypto.Secp256k1.Sign.X86_64
