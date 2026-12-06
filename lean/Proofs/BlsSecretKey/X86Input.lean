import Proofs.BlsSecretKey.Arithmetic
import Proofs.BlsSecretKey.X86Code
import Proofs.KzgFrFromDigest.X86Entry
import Proofs.Poly1305.X86AeadTagIO

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.FrFromDigest (decodeWord reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open Crypto.P256.ModAdd (Words)
open Crypto.Poly1305.X86_64 (loadWord move_effect)
open Crypto.X86_64 (byteView byteView_read64)

def keyRegisters (s : Cpu) : Words := ⟨s.regs.get .rax, s.regs.get .rcx, s.regs.get .rdx, s.regs.get .r8⟩

def loadedLimb (s : Cpu) (reg : GPR) (offset : Val) (width : Nat) : Cpu :=
  { s with regs := s.regs.set reg (decodeWord (byteView s.mem) (s.regs.get .rdi + offset)),
           rip := s.rip + BitVec.ofNat 64 (width + 3) }

theorem load_limb (s : Cpu) (reg : GPR) (offset : Val) (width : Nat) (live : s.ms = none) :
    execute (loadLimb reg offset width) s = loadedLimb s reg offset width := by
  have load : step (loadWord reg .rdi offset width) s = {s with
      regs := s.regs.set reg (s.mem.readSize .q (s.regs.get .rdi + offset))
      rip := s.rip + BitVec.ofNat 64 width} := by
    rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
    simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg]
  simp only [loadLimb, execute, List.foldl_cons, List.foldl_nil, load]
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word,
    loadedLimb, byteView_read64, ← reverse_load_word, BitVec.ofNat_add, BitVec.add_assoc]

private theorem or_word_effect (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg dst) (.reg src), len⟩ s =
      let value := s.regs.get dst ||| s.regs.get src
      { s with
        regs := s.regs.set dst value
        flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_or_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem combine_effect (s : Cpu) (live : s.ms = none) :
    let out := execute combine s
    out.regs.get .r9 = anyWord (keyRegisters s) ∧ keyRegisters out = keyRegisters s ∧ out.mem = s.mem ∧
      out.rip = s.rip + 12#64 ∧ out.ms = none := by
  simp (config := {decide := true}) [combine, execute, move_effect, or_word_effect, live,
    anyWord, keyRegisters, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.or_assoc]

end Crypto.BlsSecretKey.X86_64
