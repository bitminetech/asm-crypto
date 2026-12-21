import Proofs.KzgRecoverCellsAndKzgProofs.RISCVIndexPath
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVLaunchPaired

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages
open IndexCheck (Request)
open IndexCheck.RISCV64 (test resume gate gate_log)
open Crypto.RISCV64 (CPU Access)

variable {c : Context} {l : Layout} {v : Input} {s t : CPU}

private theorem seen (s : CPU) (v : Input) :
    testEvents v s = [[.fetch s.pc 4]] := by
  rfl

theorem Launch.scanPaired (d : Launch c l v s) (e : Launch c l v t)
    (h : ScanAccess c l v s) (g : ScanAccess c l v t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ xs ys zs, Path c s xs (invoked s v) ∧ Path c t xs (invoked t v) ∧
      Checked c l v s ys zs ∧ Checked c l v t ys zs ∧
      (xs ++ ys ++ zs).length ≤ 5 * v.indices.length + 50 := by
  obtain ⟨xs,left,right,len⟩ := d.paired e sp
  have one := d.checked h
  have two := e.checked g
  have pc := d.loaded.pc.trans e.loaded.pc.symm
  have same : scanEvents l v s = scanEvents l v t := by
    rw [scanEvents,scanEvents,pc]
  have testEq : testEvents v (inspected s v) = testEvents v (inspected t v) := by
    rw [seen _ _,seen (inspected t v) _,one.position,two.position,pc]
  rw [← same,← testEq] at two
  refine ⟨xs,_,_,left,right,one,two,?_⟩
  have bound : (scanEvents l v s).length ≤ 5 * v.indices.length + 5 :=
    IndexCheck.RISCV64.Entry.traceCost l.indices (.recover v) s.pc
  have cost : (testEvents v (inspected s v)).length = 1 := by
    rw [seen _ _]
    rfl
  rw [List.length_append,List.length_append,cost]
  omega

#print axioms Launch.scanPaired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
