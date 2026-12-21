import Proofs.BlsXmd.X86Operations
import Proofs.KzgRecoverCellsAndKzgProofs.X86Blocks

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsXmd.X86_64 (addRR)

theorem pointers (s : Cpu) (live : s.ms = none) :
    let t := execute (code .pointers) s
    t.rip = s.rip + 22#64 ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp + s.mem.readSize .q (s.regs.get .rbp + 8#64) ∧
    t.regs.get .r12 = s.regs.get .r12 + s.mem.readSize .q (s.regs.get .r12 + 8#64) ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = t.regs.get .rbp ∧
    t.regs.get .rsi = s.regs.get .rsp := by
  simp (config := {decide := true}) [code,pointer,execute,load_word_effect,addRR,move_effect,
    lea_reg,live,Regs.get_set_ne,BitVec.add_assoc]
  rfl

#print axioms pointers
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
