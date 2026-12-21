import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayScalars

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

def lastMemory (s : Cpu) :=
  let m := s.mem.writeSize .q (s.regs.get .rsp + 80#64)
    (s.regs.get .rax + s.regs.get .rcx * 2160#64 + 112#64)
  let m := m.writeSize .q (s.regs.get .rsp + 104#64) 0
  m.writeSize .q (s.regs.get .rsp + 88#64) 0

theorem finish_effect (s : Cpu) (live : s.ms = none) :
    let t := execute finish s
    Keep s t ∧ t.rip = s.rip + 35#64 ∧
    t.mem = lastMemory s := by
  simp only [execute,finish,store,clear,List.foldl_cons,List.foldl_nil]
  rw [times_effect _ _ live,step_lea _ _ _ (by exact live) rfl,store_effect _ _ _ _ _ (by exact live)]
  simp (disch := exact live) only [fromReg,store_imm_q]
  simp (config := {decide := true}) [Keep,lastMemory,Value.writeView_q,Ea.offset,Scale.toVal,
    Regs.get_set_ne,BitVec.add_assoc,live]

#print axioms finish_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
