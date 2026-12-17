import Proofs.BlsG2Uncompress.RISCVParserFrame
import Proofs.BlsG2Uncompress.RISCVRejectPair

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
open Crypto.BlsFpFromBytes.StandardRISCV64 (stack_sub)

structure FiniteCaller (base : Addr) (s : CPU) where
  memory : CallerMemory s
  initial : ParseStart base (finiteEntry s)
  compressed : (callerBytes s)[0] &&& 0x80 ≠ 0
  ordinary : (callerBytes s)[0] &&& 0x40 = 0

theorem finite_input (mem : CallerMemory s) : finiteBytes (finiteEntry s) = callerBytes s := by
  rw [finiteBytes, (finite_entry_state s).2.1, (finite_entry_state s).2.2.2.2,
    saved_input_bytes s (caller_entry_access mem)]
  rfl

theorem FiniteCaller.reject (caller : FiniteCaller base s)
    (bad : coefficient high (finiteEntry s) = none) : reference (callerBytes s) = none := by
  rw [finite_reference _ caller.compressed caller.ordinary]
  rw [coefficient, finite_input caller.memory] at bad
  cases high
  · change Crypto.BlsFpFromBytes.reference (lowBytes (callerBytes s)) = none at bad
    rw [bad]
    cases Crypto.BlsFpFromBytes.reference (highBytes (callerBytes s)) <;> rfl
  · change Crypto.BlsFpFromBytes.reference (highBytes (callerBytes s)) = none at bad
    rw [bad]
    rfl

theorem parser_working_stack (memory : CallerMemory s) (p : Addr) (hit : (finiteParserWorking (finiteEntry s)).Contains p) :
    (callerStack s).Contains p ∧ ¬(captureSavedRegion s).Contains p := by
  have room := memory.room
  have sp := finite_entry_stack_base memory
  have sub := stack_sub 240 (by omega : 240 ≤ ((finiteEntry s).reg 2#5).toNat)
  change ((finiteEntry s).reg 2#5 - 240#64).toNat ≤ p.toNat ∧
    p.toNat < ((finiteEntry s).reg 2#5 - 240#64).toNat + 624 at hit
  rw [sub, sp] at hit
  change ((callerStack s).base.toNat ≤ p.toNat ∧ p.toNat < (callerStack s).base.toNat + 1936) ∧
    ¬((captureSavedRegion s).base.toNat ≤ p.toNat ∧ p.toNat < (captureSavedRegion s).base.toNat + 104)
  rw [caller_stack_base memory, saved_region_base memory]
  omega

theorem Parsing.restore_reads (path : Parsing base (finiteEntry s) high events t)
    (caller : FiniteCaller base s) :
    ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 400 slot) .double).permitted t.mem = true := by
  intro slot member
  rw [(path.anchors caller.initial.access).stack]
  apply path.stable.keeps_access
  exact header_restore_access caller.memory (finite_entry_state s).1 (finite_entry_state s).2.2.2.2 slot member

structure ParserRejected (s out : CPU) : Prop extends SerialResult s out, SerialABI s out where
  outside : ∀ p, ¬(callerStack s).Contains p → out.mem.cells p = s.mem.cells p
  fixed : Fixed (finiteEntry s) out
  failed : reference (callerBytes s) = none

theorem Parsing.rejected (path : Parsing base (finiteEntry s) high events t)
    (caller : FiniteCaller base s) (bad : coefficient high (finiteEntry s) = none)
    {back} (returnedPath : Replay base t back (returned false t)) :
    ParserRejected s (returned false t) := by
  have saved := (path.anchors caller.initial.access).stack.trans (finite_entry_state s).1
  have no := caller.reject bad
  have effect := returned_effect false t
  have stack : (returned false t).reg 2#5 = s.reg 2#5 := by
    rw [effect.2.1, saved, BitVec.sub_add_cancel]
  have keep (p : Addr) (away : ¬(finiteParserWorking (finiteEntry s)).Contains p) :
      (returned false t).mem.cells p = (execute capture s).mem.cells p := by
    rw [effect.2.2, path.outside caller.initial p away, (finite_entry_state s).2.2.2.2]
  refine ⟨result_reject no effect.1 stack,
    serial_abi_of_slots caller.memory (restored_slots false t saved) ?_, ?_,
    (path.fixed caller.initial.ready).trans (returnedPath.fixed (caller.initial.ready.advance path.stable).image), no⟩
  · intro p hit
    exact keep p (fun inWork => (parser_working_stack caller.memory p inWork).2 hit)
  · intro p away
    exact (keep p (fun h => away (parser_working_stack caller.memory p h).1)).trans
      (capture_preserves_outside s p (saved_region_valid caller.memory) (fun h => away (saved_in_caller_stack caller.memory p h)))

theorem ParserRejected.unchanged (h : ParserRejected s t) (mem : CallerMemory s)
    (p : Addr) (hit : (callerOutput s).Contains p) : t.mem.cells p = s.mem.cells p :=
  h.outside p (fun inside => mem.stackOutput p ⟨inside, hit⟩)

#print axioms finite_input
#print axioms FiniteCaller.reject
#print axioms parser_working_stack
#print axioms Parsing.restore_reads
#print axioms Parsing.rejected
#print axioms ParserRejected.unchanged

end Crypto.BlsG2Uncompress.RISCV64
