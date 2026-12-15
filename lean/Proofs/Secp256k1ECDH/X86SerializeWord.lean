import Proofs.Secp256k1ECDH.X86SerializeLoad

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- A serializer word reverses one 64-bit limb and writes it to the output. -/
theorem coordinate_word_effect (s : Cpu) (r : GPR) (off : Nat) (live : s.ms = none) :
    execute (coordinateWord r off) s =
      { s with
        regs := s.regs.set .rax (Value.bswap .q (s.regs.get r))
        mem := s.mem.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 off) (Value.bswap .q (s.regs.get r))
        rip := s.rip + 10#64 } := by
  simp only [coordinateWord, execute, List.foldl_cons, List.foldl_nil]
  rw [show (⟨.mov .q (.reg .rax) (.reg r), 3⟩ : Instr) = Crypto.Poly1305.X86_64.move .rax r from rfl,
    Crypto.Poly1305.X86_64.move_effect _ _ _ live]
  have midLive : ({s with regs := s.regs.set .rax (s.regs.get r), rip := s.rip + 3#64} : Cpu).ms = none := live
  rw [swap_quad_effect _ _ _ midLive]
  simp only [Regs.get_set_same, Regs.set_set_same]
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Secp256k1.ECDH.X86_64
