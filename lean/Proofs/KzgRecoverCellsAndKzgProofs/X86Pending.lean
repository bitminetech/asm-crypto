import Proofs.KzgRecoverCellsAndKzgProofs.X86Advance

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open BatchResult (required)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.Kzg.VerifyBlobKzgProofBatch
variable {l : Layout} {v : Input} {s t : Cpu}

def pending (s : Cpu) := beginChecks (guarded s)

def workArgs (l : Layout) (s : Cpu) : Registers :=
  {initial l s with work := l.work + 8}

theorem Entry.running (h : Entry l v s) : (guarded s).ms = none := by
  have fit : BatchImages.BlobCount (count (started s) false) := by simp [BatchImages.BlobCount,count]
  exact (guard_effect (started s) false h.start.2.2.2.2.2 fit
    (by rw [h.start.1,BitVec.add_assoc];exact h.target)).2.2

def spilled (s : Cpu) := (stackMemory .recover s).writeSize .q (stack s).body (loadCount (guarded s))

theorem savedCount (fit : (stack s).fits) :
    Layout.StackOnly (stack s) (byteView s.mem) (byteView (spilled s)) := by
  rw [spilled,byteView_write64]
  apply (saved fit).trans
  apply Layout.StackOnly.of_region (split fit).localValid (split fit).localIn
  have fact := StackSlots.Preserved.write (m := byteView (stackMemory .recover s)) (n := byteView (stackMemory .recover s))
    (p := (stack s).body) (size := 40) (fun _ _ => rfl) 0#64 (loadCount (guarded s)) (by decide)
  rw [BitVec.add_zero] at fact
  exact fact

theorem Entry.checked (h : Entry l v s) (enough : required 0 ≤ v.capacity) :
    (pending s).rip = s.rip + 71#64 ∧
    bank (pending s) = workArgs l s ∧ ((pending s).regs.get .rax).toNat = v.indices.length ∧
    (pending s).mem = spilled s ∧ (pending s).ms = none := by
  have idx : (guarded s).regs.get .rbp = l.indices.area.base := congrArg Registers.indices h.guardedArgs
  obtain ⟨pos,memory⟩ := h.branch
  rw [if_neg (Nat.not_lt.mpr enough)] at pos
  obtain ⟨p,b,d,m,live⟩ := advance (guarded s) h.running
  unfold pending
  rw [p,pos,BitVec.add_assoc,b,h.guardedArgs,d]
  refine ⟨rfl,rfl,?_,?_,live⟩
  · rw [loadCount,idx,memory,byteView_read64]
    exact h.contents.counts.1
  · have sp : (guarded s).regs.get .rsp = (stack s).body := congrArg Registers.top h.guardedArgs
    rw [m,memory,sp]
    rfl

#print axioms Entry.running
#print axioms savedCount
#print axioms Entry.checked
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
