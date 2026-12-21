import Proofs.KzgRecoverCellsAndKzgProofs.ARMEnter
import Proofs.KzgRecoverCellsAndKzgProofs.ARMCountStage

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

def started (s : State) := runDecoded (startCode .recover) s
def guarded (s : State) := runDecoded (guardOps false) (started s)
def front (s : State) := decodedEvents (startCode .recover) s ++ decodedEvents (guardOps false) (started s)

theorem Entry.start (h : Entry l v s) :
    (started s).pc = s.pc + 52#64 ∧
    (started s).sp = (stack s).body ∧ (started s).mem = frameMem s 96 ∧
    (started s).readReg64 .x22 = l.work ∧ (capacity (started s) false).toNat = v.capacity ∧
    (started s).mem.canRead ((started s).readReg64 .x22) 8 = true := by
  obtain ⟨_,p,z,m,_,_,_,args⟩ := start_effect .recover s h.frame.align h.frame.aligned h.frame.write h.frame.list
  simp only [arguments] at args
  have w : (started s).readReg64 .x22 = s.readReg64 .x3 := args.2.2
  refine ⟨p,z,m,w.trans h.work,?_,?_ ⟩
  · change ((started s).mem.read64 ((started s).readReg64 .x22)).toNat = _
    rw [w]
    unfold started
    rw [m]
    exact h.cap
  · rw [w]
    unfold started
    rw [m]
    exact h.frame.scratch

theorem Entry.branch (h : Entry l v s) :
    (guarded s).pc = s.pc + (if v.capacity < required 0 then 1104#64 else 72#64) ∧
    (guarded s).mem = frameMem s 96 := by
  obtain ⟨p,_,m,_,cap,grant⟩ := h.start
  have fit : BatchImages.BlobCount (count (started s) false) := by simp [BatchImages.BlobCount,count]
  obtain ⟨pos,mem,_⟩ := guard_effect (started s) false fit grant
  refine ⟨?_,mem.trans m⟩
  unfold guarded
  rw [pos,cap,p,BitVec.add_assoc]
  change s.pc + (_ + (if v.capacity < required 0 then 1052#64 else 20#64)) = _
  split <;> rfl

#print axioms Entry.start
#print axioms Entry.branch
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance
