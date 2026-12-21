import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRootIndexRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.RootIndex
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed)
open Transform (Log)
open Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

structure Ready (c : Context) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + 444#64
  image : Installed c s
  src : s.reg 12 = BitVec.ofNat 64 i
  count : s.reg 13 = 7#64
  acc : s.reg 14 = 0

structure Run (c : Context) (i : Nat) (s : CPU) (xs : Log) (t : CPU) : Prop where
  path : Blocks.Path c s xs t
  pc : t.pc = c.base + 462#64
  stable : Stable s t
  value : t.reg 14 = BitVec.ofNat 64 (Short.reverse i)

variable {c : Context} {s t : CPU} {i : Nat}

def trace (c : Context) := revLog (c.base + 360#64) 7

theorem Ready.run (h : Ready c i s) (lt : i < 128) :
    ∃ t, Run c i s (trace c) t := by
  obtain ⟨t,path,pc,stable,value⟩ := rev_run (c := c) 7 (by decide) s h.image h.pc h.count
  refine ⟨t,path,pc,stable,?_⟩
  rw [value,h.src,h.acc]
  exact Short.loop lt

theorem Ready.paired (h : Ready c i s) (k : Ready c i t) (lt : i < 128) :
    ∃ xs : Log, ∃ y z, Run c i s xs y ∧ Run c i t xs z ∧ xs.length = 50 := by
  obtain ⟨y,a⟩ := h.run lt
  obtain ⟨z,b⟩ := k.run lt
  exact ⟨_,y,z,a,b,rev_length _ 7⟩

#print axioms Ready.run
#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.RootIndex
