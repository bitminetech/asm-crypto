import Proofs.KzgVerifyCellKzgProofBatch.X86RowReport

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Edge (report Failed)

def rejected (proof : Bool) (s : Cpu) :=
  report proof (gated (if proof then .proofs else .commitments) s)

structure Reject (c : Context) (proof : Bool) (s : Cpu) : Prop where
  gate : Return c (if proof then .proofs else .commitments) false s
  target : canonical (c.base + 2327#64) = true
  rights : Edge.Grants c (.reject proof) (gated (if proof then .proofs else .commitments) s)

variable {c : Context} {proof : Bool} {s t : Cpu}

theorem Reject.enter (h : Reject c proof s) :
    Failed c proof (gated (if proof then .proofs else .commitments) s) := by
  obtain ⟨keep,mem,_⟩ := gate_frame (if proof then .proofs else .commitments) s
  exact ⟨h.gate.position,Blocks.sameImage h.gate.image mem,
    keep.2.2.2.2.2.2.2.trans h.gate.live,h.target,h.rights⟩

theorem Reject.effect (h : Reject c proof s) :
    let u := rejected proof s
    u.regs.get .rax = (if proof then 14 else 13) ∧
    u.rip = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    u.regs.get .rsp = s.regs.get .rsp ∧ u.mem = s.mem ∧ u.ms = none := by
  obtain ⟨code,pc,sp,mem,live⟩ := h.enter.effect
  obtain ⟨keep,m,_⟩ := gate_frame (if proof then .proofs else .commitments) s
  exact ⟨code,pc,sp.trans keep.1,mem.trans m,live⟩

theorem Reject.paired (h : Reject c proof s) (g : Reject c proof t) :
    ∃ log, Path c s log (rejected proof s) ∧ Path c t log (rejected proof t) ∧
      log.length = 4 := by
  obtain ⟨head,l,r,a⟩ := h.gate.paired g.gate
  obtain ⟨tail,u,w,b⟩ := h.enter.paired g.enter
  exact ⟨_,l.append u,r.append w,by rw [List.length_append,a,b]⟩

#print axioms Reject.enter
#print axioms Reject.effect
#print axioms Reject.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
