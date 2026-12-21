import Proofs.KzgRecoverCellsAndKzgProofs.X86Enter
import Proofs.KzgRecoverCellsAndKzgProofs.X86CountStage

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
open Crypto.Poly1305.X86_64 (callerStack)
variable {l : Layout} {v : Input} {s t : Cpu}

def started (s : Cpu) := execute (startCode .recover) s
def guarded (s : Cpu) := execute (guardOps false) (started s)
def front (s : Cpu) := rangeEvents (startCode .recover) s ++ rangeEvents (guardOps false) (started s)

theorem Entry.start (h : Entry l v s) :
    (started s).rip = s.rip + 32#64 ∧
    (started s).regs.get .rsp = (stack s).body ∧ (started s).mem = stackMemory .recover s ∧
    (started s).regs.get .r13 = l.work ∧ (capacity (started s) false).toNat = v.capacity ∧ (started s).ms = none := by
  obtain ⟨live,p,z,m,_,args⟩ := start_effect .recover s h.live
  simp only [arguments] at args
  have w : (started s).regs.get .r13 = s.regs.get .rcx := args.1
  refine ⟨p,z.trans (body s),m,w.trans h.work,?_,live⟩
  · change ((started s).mem.readSize .q ((started s).regs.get .r13)).toNat = _
    rw [w]
    unfold started
    rw [m]
    exact h.cap

theorem Entry.branch (h : Entry l v s) :
    (guarded s).rip = s.rip + (if v.capacity < required 0 then 1354#64 else 59#64) ∧
    (guarded s).mem = stackMemory .recover s := by
  obtain ⟨p,_,m,_,cap,grant⟩ := h.start
  have fit : BatchImages.BlobCount (count (started s) false) := by simp [BatchImages.BlobCount,count]
  obtain ⟨pos,mem,_⟩ := guard_effect (started s) false grant fit (by rw [p,BitVec.add_assoc];exact h.target)
  refine ⟨?_,mem.trans m⟩
  unfold guarded
  rw [pos,cap,p,BitVec.add_assoc]
  change s.rip + (_ + (if v.capacity < required 0 then 1322#64 else 27#64)) = _
  split <;> rfl

#print axioms Entry.start
#print axioms Entry.branch
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
