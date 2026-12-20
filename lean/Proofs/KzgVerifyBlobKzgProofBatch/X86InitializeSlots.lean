import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeStrides

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Calculate (move shift add_step)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs


def slotMem (s : Cpu) :=
  let m1 := s.mem.writeSize .q (s.regs.get .rsp + 0#64) (s.regs.get .rax)
  let m2 := m1.writeSize .q (s.regs.get .rsp + 8#64) (s.regs.get .rax + s.regs.get .rcx)
  let m3 := m2.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rax + s.regs.get .rcx + s.regs.get .rcx)
  let m4 := m3.writeSize .q (s.regs.get .rsp + 24#64) (s.regs.get .rax + s.regs.get .rcx + s.regs.get .rcx + s.regs.get .rdx)
  let m5 := m4.writeSize .q (s.regs.get .rsp + 32#64) (s.regs.get .rax + s.regs.get .rcx + s.regs.get .rcx + s.regs.get .rdx + s.regs.get .rdx)
  let m6 := m5.writeSize .q (s.regs.get .rsp + 40#64) (s.regs.get .rax + s.regs.get .rcx + s.regs.get .rcx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rdx)
  let m7 := m6.writeSize .q (s.regs.get .rsp + 48#64) (s.regs.get .rax + s.regs.get .rcx + s.regs.get .rcx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rdx)
  let m8 := m7.writeSize .q (s.regs.get .rsp + 56#64) (s.regs.get .rax + s.regs.get .rcx + s.regs.get .rcx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rcx)
  m8

theorem advance_effect (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (advance r) s =
      { s with regs := s.regs.set .rax (s.regs.get .rax + s.regs.get r)
               rip := s.rip + 3#64
               flags := Flags.add .q (s.regs.get .rax) (s.regs.get r) s.flags } := by
  unfold advance addReg
  rw [add_step _ _ _ _ live rfl]
  simp [Cpu.readOperand,Cpu.getReg,Value.trunc_q]

theorem slots_effect (s : Cpu) (live : s.ms = none) :
    let t := execute slots s
    Keep s t ∧ t.mem = slotMem s ∧ t.rip = s.rip + 60#64 ∧
    t.regs.get .rax = s.regs.get .rax + s.regs.get .rcx + s.regs.get .rcx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rdx + s.regs.get .rcx := by
  simp only [execute,slots,store,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [store_effect,advance_effect]
  simp (config := {decide := true}) [Keep,slotMem,Regs.get_set_ne,BitVec.add_assoc]

#print axioms advance_effect
#print axioms slots_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
