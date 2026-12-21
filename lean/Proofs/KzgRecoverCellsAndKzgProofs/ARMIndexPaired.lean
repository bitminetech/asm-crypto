import Proofs.KzgRecoverCellsAndKzgProofs.ARMIndexPath
import Proofs.KzgRecoverCellsAndKzgProofs.ARMLaunchPaired

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages
open IndexCheck (Request)
open IndexCheck.ARM64 (test resume gate gate_log)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {s t : State}

private theorem seen (s : State) (v : Input) :
    testEvents v s = [⟨s.pc,s.pc + (if s.readReg64 .x0 = 0 then 4#64 else 940#64),s.sp,s.sp,[]⟩] := by
  rw [testEvents,gate_log,gate]
  rfl

theorem Launch.scanPaired (d : Launch c l v s) (e : Launch c l v t)
    (h : ScanAccess c l v s) (g : ScanAccess c l v t)
    (sp : s.sp = t.sp) :
    ∃ xs ys zs, Path c s xs (invoked s v) ∧ Path c t xs (invoked t v) ∧
      Checked c l v s ys zs ∧ Checked c l v t ys zs ∧
      (xs ++ ys ++ zs).length ≤ 5 * v.indices.length + 47 := by
  obtain ⟨xs,left,right,len⟩ := d.paired e sp
  have one := d.checked h
  have two := e.checked g
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  have stk : stack s = stack t := by simp only [stack,sp]
  have same : scanEvents l v s = scanEvents l v t := by
    rw [scanEvents,scanEvents,pc,stk]
  have testEq : testEvents v (inspected s v) = testEvents v (inspected t v) := by
    rw [seen _ _,seen (inspected t v) _,one.position,two.position,one.prior.stack,two.prior.stack,one.status.same two.status ⟨rfl,rfl⟩,stk,pc]
  rw [← same,← testEq] at two
  refine ⟨xs,_,_,left,right,one,two,?_⟩
  have bound : (scanEvents l v s).length ≤ 5 * v.indices.length + 4 :=
    IndexCheck.ARM64.Entry.traceCost l.indices (.recover v) s.pc (stack s).body
  have cost : (testEvents v (inspected s v)).length = 1 := by
    rw [seen _ _]
    rfl
  rw [List.length_append,List.length_append,cost]
  omega

#print axioms Launch.scanPaired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
