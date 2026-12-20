import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightSite
import Proofs.KzgVerifyBlobKzgProofBatch.X86LoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.WeightInvariant

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Loops (Guard Back test back)

def loop (p : Bool) : Loop := if p then .products else .powers
def tested (p : Bool) (s : Cpu) := Crypto.ChaCha20.X86_64.execute (test (loop p)) s
def guardLog (p : Bool) (s : Cpu) : Events := Crypto.Kzg.CellChallenge.X86_64.eventsFor (test (loop p)) s

def resume (_p : Bool) (s : Cpu) := s

def next (p : Bool) (s : Cpu) := Crypto.ChaCha20.X86_64.execute (back (loop p)) (resume p s)
def jumpLog (p : Bool) (s : Cpu) : Events :=
  Crypto.Kzg.CellChallenge.X86_64.eventsFor (back (loop p)) (resume p s)

structure Exit (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) : Prop where
  jump : Back (loop p) ctx.profile ctx.base i n ctx.adx ctx.auth (resume p s)
  valid : (⟨Loops.addr (resume p s),8⟩ : Region).Valid
  free : (⟨Loops.addr (resume p s),8⟩ : Region).Disjoint r

variable {ctx : Context} {s t : Cpu} {p : Bool} {n i : Nat} {r : Region}

theorem resume_state (p : Bool) (s : Cpu) :
    PointArgs.sp (resume p s) = PointArgs.sp s ∧ (resume p s).mem = s.mem := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem Exit.state (h : Exit ctx r n i p s) (lt : i < n) :
    PointArgs.sp (next p s) = PointArgs.sp s ∧
    ∀ q, r.Contains q → (byteView (next p s).mem).cells q = (byteView s.mem).cells q := by
  refine ⟨(h.jump.state lt).2.1.trans (resume_state p s).1,?_⟩
  have kept := (h.jump.frame r h.valid h.free).2
  rw [(resume_state p s).2] at kept
  exact kept

theorem guard_same (h : Guard (loop p) ctx.profile ctx.base i n ctx.adx ctx.auth s)
    (k : Guard (loop p) ctx.profile ctx.base i n ctx.adx ctx.auth t) (stack : PointArgs.sp s = PointArgs.sp t) :
    guardLog p s = guardLog p t :=
  (Loops.public_logs (loop p) s t h.live k.live (h.pc.trans k.pc.symm) stack).1

theorem Exit.trace (h : Exit ctx r n i p s) (k : Exit ctx r n i p t)
    (stack : PointArgs.sp s = PointArgs.sp t) : jumpLog p s = jumpLog p t := by
  have sp := (resume_state p s).1.trans (stack.trans (resume_state p t).1.symm)
  have same := (Loops.public_logs (loop p) (resume p s) (resume p t)
    h.jump.live k.jump.live (h.jump.pc.trans k.jump.pc.symm) sp).2
  exact same

#print axioms resume_state
#print axioms Exit.state
#print axioms guard_same
#print axioms Exit.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
