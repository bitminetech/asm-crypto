import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayPoints

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect)
open Crypto.Kzg.Challenge.X86_64 (move_q)

open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

private theorem shift_effect (s : Cpu) (n : BitVec 8) (live : s.ms = none)
    (nz : Flags.shiftCount .q n ≠ 0) :
    X86.step (shift n) s =
      let t := X86.step (shift n) s
      {s with regs := s.regs.set .rdx (s.regs.get .rdx <<< Flags.shiftCount .q n),
              rip := s.rip + 4#64, flags := t.flags, oracle := t.oracle} :=
  scale_step s .rdx n live nz

def scalarMemory (s : Cpu) :=
  let m1 := s.mem.writeSize .q (s.regs.get .rsp + 40#64) (s.regs.get .rax + (s.regs.get .rcx <<< 11))
  let m2 := m1.writeSize .q (s.regs.get .rsp + 48#64) (s.regs.get .rax + (s.regs.get .rcx <<< 11) + (s.regs.get .rcx <<< 5))
  let m3 := m2.writeSize .q (s.regs.get .rsp + 56#64) (s.regs.get .rax + (s.regs.get .rcx <<< 11) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5))
  let m4 := m3.writeSize .q (s.regs.get .rsp + 64#64) (s.regs.get .rax + (s.regs.get .rcx <<< 11) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5))
  let m5 := m4.writeSize .q (s.regs.get .rsp + 72#64) (s.regs.get .rax + (s.regs.get .rcx <<< 11) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5))
  m5

theorem scalars_effect (s : Cpu) (live : s.ms = none) :
    let t := execute scalars s
    Keep s t ∧ t.mem = scalarMemory s ∧ t.rip = s.rip + 54#64 ∧
    t.regs.get .rcx = s.regs.get .rcx ∧
    t.regs.get .rax = s.regs.get .rax + (s.regs.get .rcx <<< 11) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5) + (s.regs.get .rcx <<< 5) := by
  simp only [execute,scalars,store,copy,List.foldl_cons,List.foldl_nil]
  rw [move_q _ _ _ _ live,shift_effect _ 11 (by exact live) (by decide)]
  simp (disch := exact live) only [store_effect,advance_effect]
  rw [move_q _ _ _ _ (by exact live),shift_effect _ 5 (by exact live) (by decide)]
  simp (disch := exact live) only [store_effect,advance_effect]
  simp (config := {decide := true}) [Keep,scalarMemory,Regs.get_set_ne,BitVec.add_assoc,
    Flags.shiftCount,live]

#print axioms scalars_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
