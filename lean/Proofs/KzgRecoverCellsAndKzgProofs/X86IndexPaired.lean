import Proofs.KzgRecoverCellsAndKzgProofs.X86IndexPath
import Proofs.KzgRecoverCellsAndKzgProofs.X86LaunchPaired

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages
open IndexCheck (Request)
open IndexCheck.X86_64 (test resume gate gate_log)
open X86
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.BlsAggregate.X86_64 (parse_test)

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}

private theorem seen (s : Cpu) (v : Input) (ok : s.ms = none) :
    testEvents v s = BatchImages.X86_64.record s.rip (test (.recover v)) [[],[]] := by
  simp only [testEvents,test,rangeEvents,parse_test _ ok]
  rfl

theorem Launch.scanPaired (d : Launch c l v s) (e : Launch c l v t)
    (h : ScanAccess c l v s) (g : ScanAccess c l v t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ xs ys zs, Path c s xs (invoked s v) ∧ Path c t xs (invoked t v) ∧
      Checked c l v s ys zs ∧ Checked c l v t ys zs ∧
      (xs ++ ys ++ zs).length ≤ 5 * v.indices.length + 45 := by
  obtain ⟨xs,left,right,len⟩ := d.paired e sp
  have one := d.checked h
  have two := e.checked g
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  have stk : stack s = stack t := by simp only [stack,sp]
  have same : scanEvents l v s = scanEvents l v t := by
    rw [scanEvents,scanEvents,pc,stk]
  have testEq : testEvents v (inspected s v) = testEvents v (inspected t v) := by
    rw [seen _ _ one.prior.live,seen (inspected t v) _ two.prior.live,one.position,two.position,pc]
  rw [← same,← testEq] at two
  refine ⟨xs,_,_,left,right,one,two,?_⟩
  have bound : (scanEvents l v s).length ≤ 5 * v.indices.length + 5 :=
    IndexCheck.X86_64.Entry.traceCost l.indices (.recover v) s.rip (stack s).child
  have cost : (testEvents v (inspected s v)).length = 2 := by
    rw [seen _ _ one.prior.live]
    rfl
  rw [List.length_append,List.length_append,cost]
  omega

#print axioms Launch.scanPaired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
