import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerGate

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def branch (s : State) := checkedCount (checkedStatus s)

structure Gate (c : Context) (n : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 688#64
  image : Installed c s
  success : s.readReg64 .x0 = 0
  count : (s.readReg64 .x26).toNat = n
  live : s.status = .Running

variable {c : Context} {s t : State} {n : Nat}

theorem Gate.first (h : Gate c n s) :
    Arrays.Keep s (checkedStatus s) ∧ (checkedStatus s).mem = s.mem ∧
    (checkedStatus s).pc = c.base + 692#64 := by
  obtain ⟨keep,mem,pc⟩ := status_effect s h.success
  exact ⟨keep,mem,by rw [pc,h.pc,BitVec.add_assoc];rfl⟩

theorem Gate.length (h : Gate c n s) :
    ((checkedStatus s).readReg64 .x26).toNat = n := by
  exact (congrArg BitVec.toNat h.first.1.2.2.2.2.2.2.2.2.1).trans h.count

theorem Gate.effect (h : Gate c n s) :
    Arrays.Keep s (branch s) ∧ (branch s).mem = s.mem ∧
    (branch s).pc = c.base + if n = 0 then 768#64 else 696#64 := by
  obtain ⟨keep,mem,pc⟩ := count_effect (checkedStatus s)
  refine ⟨h.first.1.trans keep,mem.trans h.first.2.1,?_⟩
  rw [branch,pc,h.first.2.2,BitVec.add_assoc,← h.length]
  have hz (v : BitVec 64) : v.toNat = 0 ↔ v = 0 :=
    ⟨fun a => BitVec.eq_of_toNat_eq a, fun a => by rw [a];rfl⟩
  simp only [hz]
  split <;> rfl

private theorem logStatus (s : State) :
    decodedEvents (code .status) s = [⟨s.pc,(checkedStatus s).pc,s.sp,s.sp,[]⟩] := by
  simp [code,checkedStatus,runDecoded,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,State.advancePC,State.setPC]
  split <;> rfl

private theorem logCount (s : State) :
    decodedEvents (code .empty) s = [⟨s.pc,(checkedCount s).pc,s.sp,s.sp,[]⟩] := by
  simp [code,checkedCount,runDecoded,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,State.advancePC,State.setPC]
  split <;> rfl

def events (s : State) :=
  decodedEvents (code .status) s ++ decodedEvents (code .empty) (checkedStatus s)

theorem Gate.path (h : Gate c n s) : Path c s (events s) (branch s) := by
  have pre := replay (c := c) .status s h.pc h.image (h.first.1.2.2.2.2.2.2.2.2.2.trans h.live)
  have post := replay (c := c) .empty (checkedStatus s) h.first.2.2
    (Blocks.sameImage h.image h.first.2.1) (h.effect.1.2.2.2.2.2.2.2.2.2.trans h.live)
  exact pre.append post

theorem Gate.paired (h : Gate c n s) (g : Gate c n t)
    (sp : s.sp = t.sp) :
    ∃ xs, Path c s xs (branch s) ∧ Path c t xs (branch t) ∧ xs.length = 2 := by
  have eq : events s = events t := by
    rw [events,events,logStatus,logStatus,logCount,logCount,← branch,← branch,
      h.effect.2.2,g.effect.2.2,h.first.2.2,g.first.2.2,h.first.1.1,g.first.1.1,h.pc,g.pc,sp]
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

#print axioms Gate.path
#print axioms Gate.paired
#print axioms Gate.length
#print axioms Gate.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
