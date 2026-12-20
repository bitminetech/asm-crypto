import Proofs.KzgVerifyBlobKzgProofBatch.X86LoopPlaced
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)

open Crypto.HMACSHA256.X86_64 (rangeEvents)
theorem observed (l : Loop) (s : Cpu) :
    eventsFor (test l) s = rangeEvents (test l) s ∧
    eventsFor (back l) s = rangeEvents (back l) s := ⟨rfl,rfl⟩

theorem public_logs (l : Loop) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor (test l) s = eventsFor (test l) t ∧ eventsFor (back l) s = eventsFor (back l) t := by
  rw [(observed l s).1,(observed l s).2,(observed l t).1,(observed l t).2]
  exact same_trace l s t ls lt pc sp

#print axioms observed
#print axioms public_logs

variable {base : BitVec 64} {i n : Nat} {s : Cpu}

theorem guard_state (l : Loop) (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).offset)
    (row : (index s).toNat = i) (count : (s.regs.get .r13).toNat = n)
    (live : s.ms = none) (target : canonical (s.rip + (x86Site l).exitDelta) = true) :
    let t := execute (test l) s
    t.rip = (if i < n then base + BitVec.ofNat 64 (x86Site l).offset + body l
      else base + BitVec.ofNat 64 (x86Site l).stop) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.regs.get .r13 = s.regs.get .r13 ∧ index t = index s := by
  rw [branch l s live target,row,count,pc]
  refine ⟨?_,?_,?_,?_,?_⟩
  · split
    · rfl
    · rw [BitVec.add_assoc]
      cases l <;> rfl
  all_goals rfl

theorem back_state (l : Loop) (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).backOffset)
    (row : (index s).toNat = i)
    (count : (s.regs.get .r13).toNat = n) (lt : i < n)
    (live : s.ms = none) (target : canonical (s.rip + (x86Site l).backDelta) = true) :
    let t := execute (back l) s
    t.rip = base + BitVec.ofNat 64 (x86Site l).offset ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ (index t).toNat = i+1 := by
  have next := (increment (index s) (s.regs.get .r13)
    (by rwa [row,count])).1
  rw [row] at next
  rw [advance l s live target,increased s live,pc]
  refine ⟨?_,?_,?_,?_⟩
  · change base + BitVec.ofNat 64 (x86Site l).backOffset + (x86Site l).backDelta = _
    unfold Site.backDelta
    bv_omega
  · rfl
  · rfl
  · change ((s.mem.writeSize .q (addr s) (index s + 1)).readSize .q (addr s)).toNat = _
    rw [Crypto.X86_64.read64_write64]
    exact next

#print axioms guard_state
#print axioms back_state
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
