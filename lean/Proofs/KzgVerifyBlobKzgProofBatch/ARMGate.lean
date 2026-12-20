import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidation

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)

structure Gate (k : Check) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (armFailure k).pc
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running

structure Exit (k : Check) (p : Placement) (base : BitVec 64) (s : State) : Prop
    extends Gate k p base s where
  stack : Readable s

def next (k : Check) (base : BitVec 64) (s : State) :=
  s.setPC (base + BitVec.ofNat 64 (nextPC k))

def passLog (k : Check) (base : BitVec 64) (s : State) :=
  ([⟨s.pc,base + BitVec.ofNat 64 (nextPC k),s.sp,s.sp,[]⟩] : List InstructionObservation)

variable {k : Check} {p : Placement} {base : BitVec 64} {s t : State}

theorem Gate.run (h : Gate k p base s) (ok : s.readReg64 .x0 = 0) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (passLog k base s) (next k base s) ∧
    (next k base s).pc = base + BitVec.ofNat 64 (nextPC k) ∧
    (next k base s).mem = s.mem := by
  exact ⟨passed h.profile k s base h.pc h.code h.live ok,rfl,rfl⟩

theorem Gate.pair (h : Gate k p base s) (g : Gate k p base t)
    (ok : s.readReg64 .x0 = 0) (good : t.readReg64 .x0 = 0) (stack : s.sp = t.sp) :
    ∃ es, LinkedExecution (fun _ : Unit => Calls.program p base) s es (next k base s) ∧
      LinkedExecution (fun _ : Unit => Calls.program p base) t es (next k base t) := by
  have eq : passLog k base s = passLog k base t := by
    unfold passLog
    rw [h.pc,g.pc,stack]
  exact ⟨_,(h.run ok).1,eq.symm ▸ (g.run good).1⟩

theorem Exit.pair {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (h : Exit k p base s) (g : Exit k p base t)
    (stack : s.sp = t.sp)
    (bad : s.readReg64 .x0 = k.raw) (err : t.readReg64 .x0 = k.raw)
    (ret : s.mem.read64 (frameBase .blob s + 8#64) = t.mem.read64 (frameBase .blob t + 8#64)) :
    ∃ es, LinkedExecution (fun _ : Unit => Calls.program p base) s es (out k s) ∧
      LinkedExecution (fun _ : Unit => Calls.program p base) t es (out k t) ∧
      reference v = ((out k s).readReg64 .x0,none) ∧ reference v = ((out k t).readReg64 .x0,none) ∧
      (out k s).mem = s.mem ∧ (out k t).mem = t.mem := by
  have left := rejected_placed fail h.profile base s h.pc h.code h.live bad h.stack.1 h.stack.2
  have rightRun := rejected_placed fail g.profile base t g.pc g.code g.live err g.stack.1 g.stack.2
  have eq := same_trace k s t (h.pc.trans g.pc.symm) stack bad err h.stack g.stack ret
  have other : LinkedExecution (fun _ : Unit => Calls.program p base) t (log k t) (out k t) := rightRun.1
  rw [← eq] at other
  exact ⟨_,left.1,other,left.2.1,rightRun.2.1,left.2.2.2.2.2.1,rightRun.2.2.2.2.2.1⟩

#print axioms Gate.run
#print axioms Gate.pair
#print axioms Exit.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
