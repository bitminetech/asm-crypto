import Proofs.KzgVerifyCellKzgProofBatch.X86Gate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Payload

open Crypto.KzgVerifyCellKzgProofBatch.Image
open Crypto.Keccak256 (byteLength)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect)
open Crypto.BlsXmd.X86_64 (addRR)

def pointer (r : GPR) (n : Nat) : List Instr :=
  [loadWord .rax r 8 n,⟨.bin .add .q (.reg r) (.reg .rax),3⟩]

def ops := pointer .rbp 4 ++ pointer .r12 5 ++ pointer .r13 4 ++ pointer .r14 4 ++
  [move .rdi .r12,⟨.lea .q .rsi (fromReg .rsp 112),5⟩]

theorem image :
    byteLength (x86Instructions.take 27) = 102 ∧
    ((x86Instructions.drop 27).take 10).mapM decodeChunk =
      some ops ∧
    byteLength (x86ADXInstructions.take 27) = 102 ∧
    ((x86ADXInstructions.drop 27).take 10).mapM decodeChunk =
      some ops := by
  decide +kernel

theorem effect (s : Cpu) (live : s.ms = none) :
    let t := execute ops s
    t.rip = s.rip + 37#64 ∧ t.mem = s.mem ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp + s.mem.readSize .q (s.regs.get .rbp + 8#64) ∧
    t.regs.get .r12 = s.regs.get .r12 + s.mem.readSize .q (s.regs.get .r12 + 8#64) ∧
    t.regs.get .r13 = s.regs.get .r13 + s.mem.readSize .q (s.regs.get .r13 + 8#64) ∧
    t.regs.get .r14 = s.regs.get .r14 + s.mem.readSize .q (s.regs.get .r14 + 8#64) ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .rdi = t.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .rsp + 112 := by
  simp (config := {decide := true}) [ops,pointer,execute,load_word_effect,addRR,move_effect,
    lea_reg,live,Regs.get_set_ne,BitVec.add_assoc]
  rfl

#print axioms image
#print axioms effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Payload
