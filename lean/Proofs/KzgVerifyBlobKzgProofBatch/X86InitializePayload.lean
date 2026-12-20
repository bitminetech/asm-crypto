import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializeStep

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


theorem payload_effect (s : Cpu) (live : s.ms = none) :
    let t := execute payload s
    t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.mem.readSize .q (s.regs.get .rsi + 8#64) + s.regs.get .rsi ∧
    t.regs.get .r12 = s.mem.readSize .q (s.regs.get .rdx + 8#64) + s.regs.get .rdx ∧
    t.regs.get .rax = s.mem.readSize .q (s.regs.get .rcx + 8#64) + s.regs.get .rcx ∧
    t.regs.get .r14 = s.regs.get .r14 + 8#64 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.rip = s.rip + 30#64 ∧ t.ms = none ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rsp + 72#64) (s.mem.readSize .q (s.regs.get .rcx + 8#64) + s.regs.get .rcx) := by
  simp only [execute,payload,pointer,addReg,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ .rbp _ _ _ live,add_step _ .rbp _ _ (by exact live) rfl,
    load_word_effect _ .r12 _ _ _ (by exact live),add_step _ .r12 _ _ (by exact live) rfl,
    load_word_effect _ .rax _ _ _ (by exact live),add_step _ .rax _ _ (by exact live) rfl,
    store_effect _ _ _ _ _ (by exact live),add_step _ .r14 _ _ (by exact live) rfl]
  simp (config := {decide := true}) [Regs.get_set_ne,Cpu.readOperand,Cpu.getReg,Value.trunc_q,
    BitVec.add_assoc,live]

#print axioms payload_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
