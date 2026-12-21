import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowReport

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU)
open Edge (report Failed)

def rejected (proof : Bool) (s : CPU) :=
  report proof (gated (if proof then .proofs else .commitments) s)

structure Reject (c : Context) (proof : Bool) (s : CPU) : Prop where
  gate : Return c (if proof then .proofs else .commitments) false s

variable {c : Context} {proof : Bool} {s t : CPU}

theorem Reject.enter (h : Reject c proof s) :
    Failed c proof (gated (if proof then .proofs else .commitments) s) := by
  obtain ⟨keep,mem,_⟩ := gate_frame (if proof then .proofs else .commitments) s
  exact ⟨h.gate.position,Blocks.sameImage h.gate.image mem⟩

theorem Reject.effect (h : Reject c proof s) :
    let u := rejected proof s
    u.reg 10 = (if proof then 14 else 13) ∧
    u.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  obtain ⟨code,pc,sp,mem⟩ := h.enter.effect
  obtain ⟨keep,m,_⟩ := gate_frame (if proof then .proofs else .commitments) s
  exact ⟨code,pc,sp.trans keep.1,mem.trans m⟩

theorem Reject.paired (h : Reject c proof s) (g : Reject c proof t) :
    ∃ log, Path c s log (rejected proof s) ∧ Path c t log (rejected proof t) ∧
      log.length = 3 := by
  obtain ⟨head,l,r,a⟩ := h.gate.paired g.gate
  obtain ⟨tail,u,w,b⟩ := h.enter.paired g.enter
  exact ⟨_,l.append u,r.append w,by rw [List.length_append,a,b]⟩

#print axioms Reject.enter
#print axioms Reject.effect
#print axioms Reject.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
