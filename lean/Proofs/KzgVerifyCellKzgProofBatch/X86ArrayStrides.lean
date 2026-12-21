import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayOps

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

def Keep (s t : Cpu) :=
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15 ∧
  t.ms = s.ms

theorem Keep.trans {s t u : Cpu} (h : Keep s t) (g : Keep t u) : Keep s u := by
  unfold Keep at *
  grind

theorem strides_effect (s : Cpu) (live : s.ms = none) :
    let t := execute strides s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 12#64 ∧
    t.regs.get .rax = s.regs.get .r15 + 278528#64 ∧
    t.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsp + 112#64) := by
  simp (config := {decide := true}) [strides,Keep,execute,lea_word_effect,load_word_effect,
    live,Regs.get_set_ne,BitVec.add_assoc]

#print axioms Keep.trans
#print axioms strides_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
