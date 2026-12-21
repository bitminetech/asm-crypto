import Proofs.KzgRecoverCellsAndKzgProofs.ARMTransformFields
import Proofs.KzgFk20.ARMReversalPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {root : Address} {s t : State} {log : Log}

def reverseBound := Crypto.KzgBitReversal.ARM64.stepBound 13 32

abbrev ReversePath {root : Address} (j : Crypto.KzgBitReversal.ARM64.Invocation root) :=
  Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Crypto.KzgBitReversal.ARM64.image root) j.cpu

structure Reordered {root : Address} (j : Crypto.KzgBitReversal.ARM64.Invocation root) (log : Log) (t : State) : Prop where
  path : ReversePath j log t
  back : Back j.cpu t
  frame : ∀ p, ¬(Crypto.KzgBitReversal.arena (j.cpu.readReg64 .x0) 13 32).Contains p →
    t.mem.cells p = j.cpu.mem.cells p
  entries : Crypto.KzgBitReversal.entries (bits := 13) (stride := 32)
      (j.cpu.readReg64 .x0) t.mem.read8 =
    Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (j.cpu.readReg64 .x0) j.cpu.mem.read8)

theorem reorder (j : Crypto.KzgBitReversal.ARM64.Invocation root) (bits : j.bits = 13) (stride : j.stride = 32)
    (path : ReversePath j log t) (ans : Crypto.KzgBitReversal.ARM64.NativeResult j t) :
    Reordered j log t := by
  have eq := ans.entriesEq
  rw [bits,stride] at eq
  refine ⟨path,?_,?_,eq⟩
  · exact ⟨ans.returns,ans.stack,ans.live,
      ans.abi.regs 19#5 (by decide +kernel),
      ans.abi.regs 20#5 (by decide +kernel),
      ans.abi.regs 21#5 (by decide +kernel),
      ans.abi.regs 22#5 (by decide +kernel),
      ans.abi.regs 23#5 (by decide +kernel),
      ans.abi.regs 24#5 (by decide +kernel),
      ans.abi.regs 25#5 (by decide +kernel),
      ans.abi.regs 26#5 (by decide +kernel),
      ans.abi.regs 27#5 (by decide +kernel),
      ans.abi.regs 28#5 (by decide +kernel)⟩
  · intro p outside
    rw [← bits,← stride] at outside
    exact ans.outside p outside

theorem reverse_pair (j k : Crypto.KzgBitReversal.ARM64.Invocation root)
    (bits : j.bits = 13) (stride : j.stride = 32)
    (bits' : k.bits = 13) (stride' : k.stride = 32)
    (stack : j.cpu.sp = k.cpu.sp)
    (state : j.cpu.readReg64 .x0 = k.cpu.readReg64 .x0)
    (len : j.cpu.readReg64 .x1 = k.cpu.readReg64 .x1)
    (width : j.cpu.readReg64 .x2 = k.cpu.readReg64 .x2)
    (link : j.cpu.readReg64 .lr = k.cpu.readReg64 .lr) :
    ∃ x y log, Reordered j log x ∧ Reordered k log y ∧ log.length ≤ reverseBound := by
  have n := bits.trans bits'.symm
  have w := stride.trans stride'.symm
  obtain ⟨x,y,es,a,b,bound,l,r⟩ := Crypto.KzgBitReversal.ARM64.paired_at j k rfl
    (imageAt := fun _ : Unit => Crypto.KzgBitReversal.ARM64.image root) (r := ())
    rfl stack state len width link n w
  rw [bits,stride] at bound
  exact ⟨x,y,es,reorder j bits stride a l,reorder k bits' stride' b r,bound⟩

#print axioms reorder
#print axioms reverse_pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Transform
