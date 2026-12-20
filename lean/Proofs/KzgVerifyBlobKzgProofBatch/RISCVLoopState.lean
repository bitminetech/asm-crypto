import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopPlaced
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

variable {base : BitVec 64} {i n : Nat} {s : CPU}

theorem guard_state (l : Loop) (pc : s.pc = base + BitVec.ofNat 64 (rvSite l).offset)
    (row : (index l s).toNat = i) (count : (s.reg 23).toNat = n) :
    let t := execute (test l) s
    t.pc = (if i < n then base + BitVec.ofNat 64 (rvSite l).offset + (if spill l then 6#64 else 4#64)
      else base + BitVec.ofNat 64 (rvSite l).stop) ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧ t.reg 23 = s.reg 23 ∧ index l t = index l s := by
  rw [branch l s,row,count,pc]
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_cases yes : i < n
    · rw [if_pos yes,if_pos yes]
    · rw [if_neg yes,if_neg yes,BitVec.add_assoc]
      cases l <;> rfl
  all_goals cases l <;> simp (config := {decide := true}) [index,CPU.reg,CPU.put]

theorem back_state (l : Loop) (pc : s.pc = base + BitVec.ofNat 64 (rvSite l).backOffset)
    (row : (if spill l then s.reg 17 else s.reg 24).toNat = i)
    (count : (s.reg 23).toNat = n) (lt : i < n) :
    let t := execute (back l) s
    t.pc = base + BitVec.ofNat 64 (rvSite l).offset ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 23 = s.reg 23 ∧ (index l t).toNat = i+1 := by
  have next := (increment (if spill l then s.reg 17 else s.reg 24) (s.reg 23)
    (by rwa [row,count])).1
  rw [row] at next
  rw [advance l s,pc]
  refine ⟨?_,?_,?_,?_⟩
  · rw [BitVec.add_assoc]
    cases l <;> rfl
  all_goals cases l <;> simp (config := {decide := true}) [advanced,index,CPU.reg,CPU.put,BlsPairingCheck.read_stored] at next ⊢
  all_goals exact next

#print axioms guard_state
#print axioms back_state
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Loops
