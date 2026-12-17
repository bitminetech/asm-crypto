import Proofs.BlsG2Uncompress.RISCVThroughRoot

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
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


open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

variable {x : Element}

theorem AfterRoot.reads (path : AfterRoot base (finiteEntry s) t x)
    (caller : FiniteCaller base s) :
    ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 400 slot) .double).permitted t.mem = true := by
  intro slot member
  rw [path.anchors.stack]
  apply path.stable.keeps_access
  exact header_restore_access caller.memory (finite_entry_state s).1 (finite_entry_state s).2.2.2.2 slot member

theorem AfterRoot.rejected (path : AfterRoot base (finiteEntry s) t x)
    (caller : FiniteCaller base s) (no : reference (callerBytes s) = none)
    {back} (returnedPath : Replay base t back (returned false t)) :
    ParserRejected s (returned false t) := by
  have saved := path.anchors.stack.trans (finite_entry_state s).1
  have effect := returned_effect false t
  have stack : (returned false t).reg 2#5 = s.reg 2#5 := by
    rw [effect.2.1, saved, BitVec.sub_add_cancel]
  have keep (p : Addr) (away : outsideWork (finiteEntry s) p) :
      (returned false t).mem.cells p = (execute capture s).mem.cells p := by
    rw [effect.2.2, path.work p away, (finite_entry_state s).2.2.2.2]
  refine ⟨result_reject no effect.1 stack,
    serial_abi_of_slots caller.memory (restored_slots false t saved) ?_, ?_,
    path.fixed.trans (returnedPath.fixed path.ready.image), no⟩
  · intro p hit
    exact keep p (outside_saved caller.memory (.inr hit))
  · intro p away
    exact (keep p (outside_saved caller.memory (.inl away))).trans
      (capture_preserves_outside s p (saved_region_valid caller.memory)
        (fun h => away (saved_in_caller_stack caller.memory p h)))

inductive FailedRoot (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | failure {events t back} (run : ThroughRoot base (finiteEntry s) events t)
      (exit : Replay base t back (returned false t)) :
      FailedRoot base s (events ++ back) (returned false t)

theorem failed_root_paired (left : FiniteCaller base s) (right : FiniteCaller base t)
    (ca : CurvePlacement base (finiteEntry s)) (cb : CurvePlacement base (finiteEntry t))
    (same : ParsePublic (finiteEntry s) (finiteEntry t)) {hi lo : FieldElement}
    (highOk : coefficient true (finiteEntry s) = some hi)
    (lowOk : coefficient false (finiteEntry s) = some lo)
    (bad : rootChoice ⟨lo,hi⟩ = none) :
    ∃ ev u v, ev.length ≤ curveLimit + 100 ∧ FailedRoot base s ev u ∧ FailedRoot base t ev v ∧
      ParserRejected s u ∧ ParserRejected t v := by
  obtain ⟨_, a, b, len, pa, pb, x, y⟩ :=
    through_root_paired left.initial right.initial ca cb same highOk lowOk
  have posa : a.pc = base + 0x20e#64 := by rw [x.pc, bad]; rfl
  have posb : b.pc = base + 0x20e#64 := by rw [y.pc, bad]; rfl
  have stack := x.anchors.stack.trans ((same.flow.regs 2#5 (by decide)).trans y.anchors.stack.symm)
  obtain ⟨_, n, p, q⟩ := finish_paired false a b posa posb stack x.ready.image y.ready.image
    x.ready.grants y.ready.grants (x.reads left) (y.reads right)
  have failA : reference (callerBytes s) = none := by rw [left.after_parse highOk lowOk, bad, Option.map_none]
  have failB : reference (callerBytes t) = none := by
    rw [right.after_parse ((same.coefficients true).symm.trans highOk)
      ((same.coefficients false).symm.trans lowOk), bad, Option.map_none]
  exact ⟨_, _, _, by rw [List.length_append]; exact Nat.add_le_add len n,
    .failure pa p, .failure pb q, x.rejected left failA p, y.rejected right failB q⟩

#print axioms AfterRoot.reads
#print axioms AfterRoot.rejected
#print axioms failed_root_paired

end Crypto.BlsG2Uncompress.RISCV64
