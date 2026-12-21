import Proofs.KzgRecoverCellsAndKzgProofs.ARMRootIndexLink

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.RootIndex
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed)
open Transform (Log)

structure Ready (c : Context) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 476#64
  image : Installed c s
  src : s.readReg64 .x9 = BitVec.ofNat 64 i
  live : s.status = .Running

structure Run (c : Context) (i : Nat) (s : State) (xs : Log) (t : State) : Prop where
  path : Blocks.Path c s xs t
  pc : t.pc = c.base + 484#64
  stable : t = reversedState s
  value : t.readReg64 .x9 = BitVec.ofNat 64 (Short.reverse i)

variable {c : Context} {s t : State} {i : Nat}

theorem Ready.paired (h : Ready c i s) (k : Ready c i t) (lt : i < 128) (sp : s.sp = t.sp) :
    ∃ xs : Log, ∃ y z, Run c i s xs y ∧ Run c i t xs z ∧ xs.length = 2 := by
  have a := reverse_linked s h.pc h.live h.image
  have b := reverse_linked t k.pc k.live k.image
  have eq : reverseLog t = reverseLog s := by rw [reverseLog,reverseLog,sp,h.pc,k.pc]
  rw [eq] at b
  refine ⟨_,_,_,⟨a,?_,rfl,reverse_value lt h.src⟩,⟨b,?_,rfl,reverse_value lt k.src⟩,rfl⟩
  · change s.pc + 8 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · change t.pc + 8 = _
    rw [k.pc,BitVec.add_assoc];rfl

#print axioms Ready.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.RootIndex
