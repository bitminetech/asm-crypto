import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializePayload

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

open Crypto.Kzg.FrMul.X86_64 (imul_low)

theorem times_step (s : Cpu) (d : GPR) (k : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.imulr .q d (.reg .r13) (some k),len⟩ s =
      let t := step ⟨.imulr .q d (.reg .r13) (some k),len⟩ s
      {s with regs := s.regs.set d (s.regs.get .r13 * k), rip := s.rip + BitVec.ofNat 64 len, flags := t.flags, oracle := t.oracle} := by
  rw [step_imulr _ _ _ _ live rfl rfl]
  simp only [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,imul_low,Bool.false_eq_true,if_false]


def Keep (s t : Cpu) :=
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧ t.ms = s.ms

theorem Keep.trans {s t u : Cpu} (h : Keep s t) (g : Keep t u) : Keep s u := by
  unfold Keep at *
  grind

theorem strides_effect (s : Cpu) (live : s.ms = none) :
    let t := execute strides s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 21#64 ∧
    t.regs.get .rax = s.regs.get .r14 + 532480#64 ∧
    t.regs.get .rcx = s.regs.get .r13 * 144#64 ∧
    t.regs.get .rdx = s.regs.get .r13 <<< 5 := by
  simp only [execute,strides,times,move,List.foldl_cons,List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live,times_step _ _ _ _ (by exact live),
    move_q _ _ _ _ (by exact live),scale_step _ .rdx _ (by exact live) (by decide)]
  simp (config := {decide := true}) [Keep,Regs.get_set_ne,BitVec.add_assoc,Flags.shiftCount,live]

#print axioms Keep.trans
#print axioms strides_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
