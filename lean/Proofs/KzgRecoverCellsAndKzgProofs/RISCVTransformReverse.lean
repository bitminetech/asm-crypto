import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformFields
import Proofs.KzgFk20.RISCVReversalPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)

variable {root : Address} {s t : CPU} {log : Log}

def reverseBound := 2 + Crypto.KzgBitReversal.RISCV64.stepBound 13 32

abbrev ReversePath {root : Address} (j : Crypto.KzgBitReversal.RISCV64.Invocation root) :=
  Crypto.Poly1305.RISCV64.Replay Crypto.KzgBitReversal.riscvInstructions root j.cpu
    (Crypto.KzgBitReversal.RISCV64.callCode 13 32)

structure Reordered {root : Address} (j : Crypto.KzgBitReversal.RISCV64.Invocation root) (log : Log) (t : CPU) : Prop where
  path : ReversePath j log t
  back : Back j.cpu t
  frame : ∀ p, ¬(Crypto.KzgBitReversal.arena (j.cpu.reg 10) 13 32).Contains p →
    t.mem.cells p = j.cpu.mem.cells p
  entries : Crypto.KzgBitReversal.entries (bits := 13) (stride := 32)
      (j.cpu.reg 10) t.mem.read8 =
    Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (j.cpu.reg 10) j.cpu.mem.read8)

theorem reorder (j : Crypto.KzgBitReversal.RISCV64.Invocation root) (bits : j.bits = 13) (stride : j.stride = 32)
    (path : ReversePath j log t) (ans : Crypto.KzgBitReversal.RISCV64.NativeResult j t) :
    Reordered j log t := by
  have eq := ans.entriesEq
  rw [bits,stride] at eq
  refine ⟨path,?_,?_,eq⟩
  · exact ⟨ans.returns,
      ans.saved 2#5 (by decide +kernel),
      ans.saved 9#5 (by decide +kernel),
      ans.saved 18#5 (by decide +kernel),
      ans.saved 19#5 (by decide +kernel),
      ans.saved 20#5 (by decide +kernel),
      ans.saved 21#5 (by decide +kernel),
      ans.saved 22#5 (by decide +kernel),
      ans.saved 23#5 (by decide +kernel),
      ans.saved 24#5 (by decide +kernel),
      ans.saved 25#5 (by decide +kernel),
      ans.saved 26#5 (by decide +kernel)⟩
  · intro p outside
    rw [← bits,← stride] at outside
    exact ans.outside p outside

theorem reverse_pair (j k : Crypto.KzgBitReversal.RISCV64.Invocation root)
    (bits : j.bits = 13) (stride : j.stride = 32)
    (bits' : k.bits = 13) (stride' : k.stride = 32)
    (state : j.cpu.reg 10 = k.cpu.reg 10)
    (len : j.cpu.reg 11 = k.cpu.reg 11)
    (width : j.cpu.reg 12 = k.cpu.reg 12)
    (link : j.cpu.reg 1 = k.cpu.reg 1) :
    ∃ x y log, Reordered j log x ∧ Reordered k log y ∧ log.length ≤ reverseBound := by
  have n := bits.trans bits'.symm
  have w := stride.trans stride'.symm
  obtain ⟨x,y,es,a,b,bound,l,r⟩ := Crypto.KzgBitReversal.RISCV64.paired_at j k rfl
    ⟨link,state,n,w,len,width⟩
  rw [bits,stride] at a bound
  rw [bits',stride'] at b
  exact ⟨x,y,es,reorder j bits stride a l,reorder k bits' stride' b r,bound⟩

#print axioms reorder
#print axioms reverse_pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
