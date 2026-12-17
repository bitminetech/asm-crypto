import Proofs.BlsG2Uncompress.RISCVNegFrame

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG2Neg (Point)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

variable {x : Element} {y : Nat × Nat}

structure ReturnReady (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + 0x1ec#64
  ready : WrapperReady base t
  anchors : Anchored (finiteEntry s) t
  stable : Stable (finiteEntry s) t
  fixed : Fixed (finiteEntry s) t
  frame : CommitFrame s t
  point : reference (callerBytes s) = some (readPoint t.mem (s.reg 11#5))

def Matched (s : CPU) (y : Nat × Nat) := signValue y = signWord (callerBytes s)[0]

theorem Committed.matched (h : Committed base s a x y)
    (answer : reference (callerBytes s) = some (Crypto.BlsG2Uncompress.finish (callerBytes s)[0] x y))
    (ok : Matched s y) : ReturnReady base s a := by
  unfold Matched at ok
  refine ⟨by rw [h.pc, if_pos ok], h.ready, h.anchors, h.stable, h.fixed, h.frame, ?_⟩
  rw [h.point, answer, Crypto.BlsG2Uncompress.finish]
  unfold signValue at ok
  rw [if_pos ok]

theorem Committed.corrected (h : Committed base s a x y) (memory : CallerMemory s)
    (answer : reference (callerBytes s) = some (Crypto.BlsG2Uncompress.finish (callerBytes s)[0] x y))
    (wrong : ¬Matched s y)
    (prefixRun : Replay base a events (negEntry base a))
    (neg : NegCall (negEntry base a) t) : ReturnReady base s t := by
  have arg := entered_effect .negate base a
  have stable := prefixRun.stable.trans neg.stable
  refine ⟨neg.pc.trans arg.resume, h.ready.advance stable,
    (h.anchors.enter .negate base).trans neg.anchors, h.stable.trans stable,
    h.fixed.trans (Fixed.trans (prefixRun.fixed h.ready.image) neg.fixed), h.neg_frame memory neg, ?_⟩
  rw [h.neg_point memory neg, answer, Crypto.BlsG2Uncompress.finish]
  unfold Matched signValue at wrong
  rw [if_neg wrong]
  rfl

theorem ReturnReady.reads (h : ReturnReady base s t) (memory : CallerMemory s) :
    ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 400 slot) .double).permitted t.mem = true := by
  intro slot member
  rw [h.anchors.stack]
  apply h.stable.keeps_access
  exact header_restore_access memory (finite_entry_state s).1 (finite_entry_state s).2.2.2.2 slot member

structure FiniteResult (s t : CPU) : Prop extends SerialResult s t, SerialABI s t where
  fixed : Fixed (finiteEntry s) t
  outside : ∀ p, ¬(callerStack s).Contains p → ¬(callerOutput s).Contains p →
    t.mem.cells p = s.mem.cells p

theorem ReturnReady.done (h : ReturnReady base s a) (memory : CallerMemory s)
    (run : Replay base a events (returned true a)) : FiniteResult s (returned true a) := by
  have saved := h.anchors.stack.trans (finite_entry_state s).1
  have effect := returned_effect true a
  have stack : (returned true a).reg 2#5 = s.reg 2#5 := by
    rw [effect.2.1, saved, BitVec.sub_add_cancel]
  refine ⟨result_accept (by rw [effect.2.2]; exact h.point) effect.1 stack,
    serial_abi_of_slots memory (restored_slots true a saved) ?_, h.fixed.trans (run.fixed h.ready.image), ?_⟩
  · rw [effect.2.2]; exact h.frame.saved
  · rw [effect.2.2]; exact h.frame.outside

theorem return_paired (ha : ReturnReady base s a) (hb : ReturnReady base t b)
    (ma : CallerMemory s) (mb : CallerMemory t) (sp : (finiteEntry s).reg 2#5 = (finiteEntry t).reg 2#5) :
    ∃ ev, ev.length ≤ 100 ∧ Replay base a ev (returned true a) ∧ Replay base b ev (returned true b) ∧
      FiniteResult s (returned true a) ∧ FiniteResult t (returned true b) := by
  obtain ⟨ev, n, p, q⟩ := finish_paired true a b ha.pc hb.pc
    (ha.anchors.stack.trans (sp.trans hb.anchors.stack.symm)) ha.ready.image hb.ready.image
    ha.ready.grants hb.ready.grants (ha.reads ma) (hb.reads mb)
  exact ⟨ev, n, p, q, ha.done ma p, hb.done mb q⟩

#print axioms Committed.matched
#print axioms Committed.corrected
#print axioms ReturnReady.reads
#print axioms ReturnReady.done
#print axioms return_paired

end Crypto.BlsG2Uncompress.RISCV64
