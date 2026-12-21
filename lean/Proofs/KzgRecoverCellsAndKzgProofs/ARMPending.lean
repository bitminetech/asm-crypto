import Proofs.KzgRecoverCellsAndKzgProofs.ARMAdvance

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.BatchImages.ARM64
open BatchResult (required)
open Crypto.HMACSHA256.ARM64 (frameMem)
variable {l : Layout} {v : Input} {s t : State}

def pending (s : State) := beginChecks (guarded s)

def workArgs (l : Layout) (s : State) : Registers :=
  {initial l s with work := l.work + 8}


theorem Entry.checked (h : Entry l v s) (enough : required 0 ≤ v.capacity) :
    (pending s).pc = s.pc + 80#64 ∧
    bank (pending s) = workArgs l s ∧ ((pending s).readReg64 .x25).toNat = v.indices.length ∧
    (pending s).mem = frameMem s 96 := by
  have idx : (guarded s).readReg64 .x20 = l.indices.area.base := congrArg Registers.indices h.guardedArgs
  obtain ⟨pos,memory⟩ := h.branch
  rw [if_neg (Nat.not_lt.mpr enough)] at pos
  have read : (guarded s).mem.canRead ((guarded s).readReg64 .x20 + 16) 8 = true := by
    rw [memory,idx]
    exact BatchImages.header_read h.space.valid.indices (h.read .indices) 16 (by decide)
  obtain ⟨p,b,d,m,live⟩ := advance (guarded s) read
  unfold pending
  rw [p,pos,BitVec.add_assoc,b,h.guardedArgs,d]
  refine ⟨rfl,rfl,?_,m.trans memory⟩
  · rw [loadCount,idx,memory]
    exact h.contents.counts.1

#print axioms Entry.checked
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
