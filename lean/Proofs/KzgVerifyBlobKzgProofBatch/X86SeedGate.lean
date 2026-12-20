import Proofs.KzgBatchInverse.X86Gate
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchInverse.X86_64 (countTested count_test)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)
open Crypto.X86_64.Linked (LinkedReplay)

def gate : List Instr := [⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩,⟨.jcc .e 100#64,2⟩]
def branch (s : Cpu) := execute gate s
def log (s : Cpu) := eventsFor gate s

theorem linked (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) 704 gate = true := by
  have all : (Calls.profiles adx).all (fun q =>
    Block.checkSequence (Calls.bytes adx q) 704 gate) = true := by cases adx <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

structure Guard (ctx : Context) (n : Nat) (s : Cpu) : Prop where
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  pc : s.rip = ctx.base + 704#64
  count : (s.regs.get .r13).toNat = n
  image : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  live : s.ms = none
  target : canonical (s.rip + 105#64) = true
  ready : Ready ctx.auth s gate

variable {ctx : Context} {n : Nat} {s t : Cpu}

theorem Guard.effect (h : Guard ctx n s) :
    (branch s).rip = ctx.base + (if n = 0 then 809#64 else 709#64) ∧
    (branch s).regs = s.regs ∧ (branch s).mem = s.mem ∧ (branch s).ms = none := by
  have pc : (countTested s).rip + 2#64 + 100#64 = s.rip + 105#64 := by
    simp only [countTested,BitVec.add_assoc]; rfl
  simp only [branch,gate,execute,List.foldl_cons,List.foldl_nil,count_test _ h.live]
  rw [step_jcc _ _ (show (countTested s).ms = none from h.live) (by intro _; rw [pc]; exact h.target)]
  have condition : Cc.e.eval (countTested s).flags = (s.regs.get .r13 == 0#64) := by
    simp [countTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,h.live⟩
  change (if (s.regs.get .r13 == 0#64) then (countTested s).rip + 2#64 + 100#64
    else (countTested s).rip + 2#64) = _
  have zero : s.regs.get .r13 = 0#64 ↔ n = 0 := by rw [← h.count];exact ⟨fun eq => by rw [eq];rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩
  rw [pc]
  simp [zero,countTested,h.pc,BitVec.add_assoc]
  split <;> rfl

theorem Guard.run (h : Guard ctx n s) :
    LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (log s) (branch s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (linked ctx.adx h.profile) h.pc h.entry h.image h.ready
  rw [obs] at path
  exact path

theorem Guard.record (h : Guard ctx n s) :
    log s = [(s.rip,gate[0],[]),(s.rip+3#64,gate[1],[])] := by
  change [_,((step _ s).rip,_,_)] = _
  rw [count_test s h.live]
  rfl

theorem Guard.trace (h : Guard ctx n s) (g : Guard ctx n t) (_stack : PointArgs.sp s = PointArgs.sp t) :
    log s = log t := by
  rw [h.record,g.record,h.pc,g.pc]

#print axioms linked
#print axioms Guard.effect
#print axioms Guard.record
#print axioms Guard.run
#print axioms Guard.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
