import Proofs.KzgVerifyCellKzgProofBatch.ARMRowReport

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
open Blocks (Context Installed Path)
open Arm64 (State)
open Edge (report Failed)

def rejected (proof : Bool) (s : State) :=
  report proof (gated (if proof then .proofs else .commitments) s)

structure Reject (c : Context) (proof : Bool) (s : State) : Prop where
  gate : Return c (if proof then .proofs else .commitments) false s

variable {c : Context} {proof : Bool} {s t : State}

theorem Reject.enter (h : Reject c proof s) :
    Failed c proof (gated (if proof then .proofs else .commitments) s) := by
  obtain ⟨keep,mem,_⟩ := gate_frame (if proof then .proofs else .commitments) s
  exact ⟨h.gate.position,Blocks.sameImage h.gate.image mem,
    keep.2.2.2.2.2.2.2.2.2.trans h.gate.live⟩

theorem Reject.effect (h : Reject c proof s) :
    let u := rejected proof s
    u.readReg64 .x0 = (if proof then 14 else 13) ∧
    u.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = .Running := by
  obtain ⟨code,pc,sp,mem,live⟩ := h.enter.effect
  obtain ⟨keep,m,_⟩ := gate_frame (if proof then .proofs else .commitments) s
  exact ⟨code,pc,sp.trans keep.1,mem.trans m,live⟩

theorem Reject.paired (h : Reject c proof s) (g : Reject c proof t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (rejected proof s) ∧ Path c t log (rejected proof t) ∧
      log.length = 3 := by
  obtain ⟨head,l,r,a⟩ := h.gate.paired g.gate sp
  obtain ⟨tail,u,w,b⟩ := h.enter.paired g.enter sp
  exact ⟨_,l.append u,r.append w,by rw [List.length_append,a,b]⟩

#print axioms Reject.enter
#print axioms Reject.effect
#print axioms Reject.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
