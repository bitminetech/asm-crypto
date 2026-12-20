import Proofs.KzgVerifyBlobKzgProofBatch.X86Validation

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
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


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)

structure Gate (k : Check) (p : Placement) (base : BitVec 64) (adx : Bool) (auth : Authority) (s : Cpu) : Prop where
  profile : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (x86Failure k).pc
  image : loaded (Calls.bytes adx p) base s
  entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base auth
  live : s.ms = none
  target : canonical (s.rip + (x86Failure k).delta) = true

structure Exit (k : Check) (p : Placement) (base : BitVec 64) (adx : Bool) (auth : Authority) (s : Cpu) : Prop
    extends Gate k p base adx auth s where
  grants : Ready auth (tested k s) (exitOps k)
  ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true

def next (k : Check) (_base : BitVec 64) (s : Cpu) :=
  tested k s

def passLog (k : Check) (_base : BitVec 64) (s : Cpu) :=
  record s.rip (test k) [[],[]]

variable {k : Check} {p : Placement} {base : BitVec 64} {s t : Cpu} {adx : Bool} {auth right : Authority}

theorem Gate.run (h : Gate k p base adx auth s) (ok : s.regs.get .rax = 0) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) auth s (passLog k base s) (next k base s) ∧
    (next k base s).rip = base + BitVec.ofNat 64 (nextPC k) ∧
    (next k base s).mem = s.mem := by
  obtain ⟨run,pos,_,mem,_⟩ := passed adx h.profile k s base auth h.pc h.image h.entry h.live ok h.target
  exact ⟨run,pos,mem⟩

theorem Gate.pair (h : Gate k p base adx auth s) (g : Gate k p base adx right t)
    (ok : s.regs.get .rax = 0) (good : t.regs.get .rax = 0) :
    ∃ es, LinkedReplay (Block.family (Calls.bytes adx p) base) auth s es (next k base s) ∧
      LinkedReplay (Block.family (Calls.bytes adx p) base) right t es (next k base t) := by
  have eq : passLog k base s = passLog k base t := by
    unfold passLog
    rw [h.pc,g.pc]
  exact ⟨_,(h.run ok).1,eq.symm ▸ (g.run good).1⟩

theorem Exit.pair {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (h : Exit k p base adx auth s) (g : Exit k p base adx right t)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (bad : s.regs.get .rax = k.raw) (err : t.regs.get .rax = k.raw) :
    ∃ es, LinkedReplay (Block.family (Calls.bytes adx p) base) auth s es (out k s) ∧
      LinkedReplay (Block.family (Calls.bytes adx p) base) right t es (out k t) ∧
      reference v = ((out k s).regs.get .rax,none) ∧ reference v = ((out k t).regs.get .rax,none) ∧
      (out k s).mem = s.mem ∧ (out k t).mem = t.mem := by
  have left := rejected_placed fail adx h.profile base auth s h.pc h.image h.entry h.live bad h.grants h.target h.ret
  have rightRun := rejected_placed fail adx g.profile base right t g.pc g.image g.entry g.live err g.grants g.target g.ret
  have eq := same_trace k s t h.live g.live (h.pc.trans g.pc.symm) stack bad err
  have other : LinkedReplay (Block.family (Calls.bytes adx p) base) right t (log k t) (out k t) := rightRun.1
  rw [← eq] at other
  exact ⟨_,left.1,other,left.2.1,rightRun.2.1,left.2.2.2.2.2.2.1,rightRun.2.2.2.2.2.2.1⟩

#print axioms Gate.run
#print axioms Gate.pair
#print axioms Exit.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
