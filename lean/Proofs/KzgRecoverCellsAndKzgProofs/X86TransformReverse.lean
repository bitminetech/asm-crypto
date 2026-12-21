import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformFields
import Proofs.KzgFk20.X86ReversalPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

variable {root : Address} {s t : Cpu} {log : Log}

def reverseBound := Crypto.KzgBitReversal.X86_64.stepBound 13 32

abbrev ReversePath {root : Address} (j : Crypto.KzgBitReversal.X86_64.Invocation root) :=
  Crypto.KzgBitReversal.X86_64.Replay Crypto.KzgBitReversal.x86Instructions root j.authority j.cpu
    (Crypto.KzgBitReversal.X86_64.callCode 13 32)

structure Reordered {root : Address} (j : Crypto.KzgBitReversal.X86_64.Invocation root) (log : Log) (t : Cpu) : Prop where
  path : ReversePath j log t
  back : Back j.cpu t
  frame : ∀ p, ¬(Crypto.KzgBitReversal.arena (j.cpu.regs.get .rdi) 13 32).Contains p →
    ¬(Crypto.KzgBitReversal.X86_64.scratchRegion j.cpu).Contains p →
    (byteView t.mem).cells p = (byteView j.cpu.mem).cells p
  entries : Crypto.KzgBitReversal.entries (bits := 13) (stride := 32)
      (j.cpu.regs.get .rdi) (byteView t.mem).read8 =
    Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (j.cpu.regs.get .rdi) (byteView j.cpu.mem).read8)

theorem reorder (j : Crypto.KzgBitReversal.X86_64.Invocation root) (bits : j.bits = 13) (stride : j.stride = 32)
    (path : ReversePath j log t) (ans : Crypto.KzgBitReversal.X86_64.NativeResult j t) :
    Reordered j log t := by
  have eq := ans.entriesEq
  rw [bits,stride] at eq
  refine ⟨path,?_,?_,eq⟩
  · exact ⟨ans.abi.link,ans.abi.stack,ans.abi.live,
      ans.abi.saved 0,
      ans.abi.saved 1,
      ans.abi.saved 2,
      ans.abi.saved 3,
      ans.abi.saved 4,
      ans.abi.saved 5⟩
  · intro p outside stack
    rw [← bits,← stride] at outside
    exact Evaluate.X86_64.same_cells (ans.outside p (fun h => h.elim outside stack))

theorem reverse_pair (j k : Crypto.KzgBitReversal.X86_64.Invocation root)
    (bits : j.bits = 13) (stride : j.stride = 32)
    (bits' : k.bits = 13) (stride' : k.stride = 32)
    (stack : j.cpu.regs.get .rsp = k.cpu.regs.get .rsp)
    (state : j.cpu.regs.get .rdi = k.cpu.regs.get .rdi)
    (len : j.cpu.regs.get .rsi = k.cpu.regs.get .rsi)
    (width : j.cpu.regs.get .rdx = k.cpu.regs.get .rdx) :
    ∃ x y log, Reordered j log x ∧ Reordered k log y ∧ log.length ≤ reverseBound := by
  have n := bits.trans bits'.symm
  have w := stride.trans stride'.symm
  obtain ⟨x,y,es,a,b,bound,l,r⟩ := Crypto.KzgBitReversal.X86_64.paired_at j k rfl
    n w state stack len width
  rw [bits,stride] at a bound
  rw [bits',stride'] at b
  exact ⟨x,y,es,reorder j bits stride a l,reorder k bits' stride' b r,bound⟩

#print axioms reorder
#print axioms reverse_pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
