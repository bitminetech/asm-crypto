import Proofs.KzgVerifyBlobKzgProofBatch.RISCVValidation

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)

structure Gate (k : Check) (p : Placement) (base : BitVec 64) (s : CPU) : Prop where
  profile : p ∈ riscvShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (rvFailure k).pc
  code : Placed.Installed p base s
  entry : CodeGrants (Calls.bytes p) base s

structure Exit (k : Check) (p : Placement) (base : BitVec 64) (s : CPU) : Prop
    extends Gate k p base s where
  grants : DataGrants ((exitOps k).map lower) (execute (test k) s)

def next (k : Check) (base : BitVec 64) (s : CPU) :=
  {s with pc := base + BitVec.ofNat 64 (nextPC k)}

def passLog (_k : Check) (_base : BitVec 64) (s : CPU) :=
  ([[Access.fetch s.pc 4]] : List (List Access))

variable {k : Check} {p : Placement} {base : BitVec 64} {s t : CPU}

theorem Gate.run (h : Gate k p base s) (ok : s.reg 10 = 0) :
    Path p base s (passLog k base s) (next k base s) ∧
    (next k base s).pc = base + BitVec.ofNat 64 (nextPC k) ∧
    (next k base s).mem = s.mem := by
  exact ⟨passed h.profile k s base h.pc h.code h.entry ok,rfl,rfl⟩

theorem Gate.pair (h : Gate k p base s) (g : Gate k p base t)
    (ok : s.reg 10 = 0) (good : t.reg 10 = 0) :
    ∃ es, Path p base s es (next k base s) ∧
      Path p base t es (next k base t) := by
  have eq : passLog k base s = passLog k base t := by
    unfold passLog
    rw [h.pc,g.pc]
  exact ⟨_,(h.run ok).1,eq.symm ▸ (g.run good).1⟩

theorem Exit.pair {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (h : Exit k p base s) (g : Exit k p base t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (bad : s.reg 10 = k.raw) (err : t.reg 10 = k.raw) :
    ∃ es, Path p base s es (out k s) ∧
      Path p base t es (out k t) ∧
      reference v = ((out k s).reg 10,none) ∧ reference v = ((out k t).reg 10,none) ∧
      (out k s).mem = s.mem ∧ (out k t).mem = t.mem := by
  have left := rejected_placed fail h.profile base s h.pc h.code h.entry bad h.grants
  have rightRun := rejected_placed fail g.profile base t g.pc g.code g.entry err g.grants
  have eq := same_trace k s t (h.pc.trans g.pc.symm) stack bad err
  have other : Path p base t (log k t) (out k t) := rightRun.1
  rw [← eq] at other
  exact ⟨_,left.1,other,left.2.1,rightRun.2.1,left.2.2.2.2.1,rightRun.2.2.2.2.1⟩

#print axioms Gate.run
#print axioms Gate.pair
#print axioms Exit.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
