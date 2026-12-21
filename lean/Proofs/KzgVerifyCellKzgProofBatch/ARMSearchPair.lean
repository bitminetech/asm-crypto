import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchTrace
import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)


def Permitted (s : State) : Part → Prop
  | .reset => s.mem.canWrite (addr s) 8 = true
  | .test => s.mem.canRead (addr s) 8 = true ∧ s.mem.canRead (s.sp + 88#64) 8 = true
  | .fetch => s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (slot s) 8 = true
  | .advance => s.mem.canRead (addr s) 8 = true ∧ s.mem.canWrite (addr s) 8 = true
  | .insert => s.mem.canRead s.sp 8 = true ∧ s.mem.canWrite (slot s) 8 = true ∧
      s.mem.canWrite (s.sp + 88#64) 8 = true
  | .publish => s.mem.canRead (addr s) 8 = true ∧ s.mem.canRead (s.sp + 8#64) 8 = true ∧
      s.mem.canWrite (destination s) 8 = true

structure At (c : Context) (p : Part) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p)
  image : Installed c s
  live : s.status = .Running
  aligned : s.spAligned = true
  rights : Permitted s p

variable {c : Context} {p : Part} {s t : State}

theorem At.certified (h : At c p s) :
    Grants c p s ∧ decodedEvents (ops p) s = record s.pc s.sp (out p s).pc (accesses s p) := by
  have f := h.rights
  cases p with
  | reset =>
    have keep := (reset_effect s h.aligned f).2.1
    exact ⟨keep.2.2.2.2.2.2.2.2.2.trans h.live,reset_trace s h.aligned f⟩
  | test =>
    have keep := (test_effect s h.aligned f.1 f.2).2.1
    exact ⟨keep.2.2.2.2.2.2.2.2.2.trans h.live,test_trace s h.aligned f.1 f.2⟩
  | fetch =>
    have keep := (fetch_effect s h.aligned f.1 f.2).2.1
    exact ⟨keep.2.2.2.2.2.2.2.2.2.trans h.live,fetch_trace s h.aligned f.1 f.2⟩
  | advance =>
    have keep := (advance_effect s h.aligned f.1 f.2).2.1
    exact ⟨keep.2.2.2.2.2.2.2.2.2.trans h.live,advance_trace s h.aligned f.1 f.2⟩
  | insert =>
    have keep := (insert_effect s h.aligned f.1 f.2.1 f.2.2).2.1
    exact ⟨keep.2.2.2.2.2.2.2.2.2.trans h.live,insert_trace s h.aligned f.1 f.2.1 f.2.2⟩
  | publish =>
    have keep := (publish_effect s h.aligned f.1 f.2.1 f.2.2).2.1
    exact ⟨keep.2.2.2.2.2.2.2.2.2.trans h.live,publish_trace s h.aligned f.1 f.2.1 f.2.2⟩

def events (p : Part) (s : State) := record s.pc s.sp (out p s).pc (accesses s p)

theorem At.path (h : At c p s) : Path c s (events p s) (out p s) := by
  have g := replay p s h.pc h.image h.certified.1
  rw [h.certified.2] at g
  exact g

def Same (s t : State) : Part → Prop
  | .fetch | .insert => slot s = slot t
  | .publish => destination s = destination t
  | _ => True

theorem At.paired (h : At c p s) (g : At c p t)
    (sp : s.sp = t.sp) (same : Same s t p)
    (target : (out p s).pc = (out p t).pc) :
    ∃ log, Path c s log (out p s) ∧ Path c t log (out p t) ∧ log.length = (ops p).length := by
  have pc := h.pc.trans g.pc.symm
  have eq : events p s = events p t := by
    cases p <;> simp only [Same] at same <;>
      simp only [events,accesses,addr,pc,sp,target,same]
  exact ⟨_,h.path,eq.symm ▸ g.path,by cases p <;> rfl⟩

#print axioms At.path
#print axioms At.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search.Block
