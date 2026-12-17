import Proofs.BlsG2Uncompress.RISCVPublishAccess
import Proofs.BlsG2Uncompress.RISCVZPair

set_option maxRecDepth 24000
set_option maxHeartbeats 620000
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
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {x : Element} {y : Nat × Nat}

def signValue (y : Nat × Nat) : Addr := BlsFp2SignBit.reference (packed y).c0 (packed y).c1

structure CommitFrame (s t : CPU) : Prop where
  saved : ∀ p, (captureSavedRegion s).Contains p → t.mem.cells p = (execute capture s).mem.cells p
  outside : ∀ p, ¬(callerStack s).Contains p → ¬(callerOutput s).Contains p →
    t.mem.cells p = s.mem.cells p

structure Committed (base : Addr) (s t : CPU) (x : Element) (y : Nat × Nat) : Prop where
  pc : t.pc = base + (if signValue y = signWord (callerBytes s)[0] then 0x1ec#64 else 0x1e2#64)
  ready : WrapperReady base t
  anchors : Anchored (finiteEntry s) t
  stable : Stable (finiteEntry s) t
  fixed : Fixed (finiteEntry s) t
  frame : CommitFrame s t
  point : readPoint t.mem (s.reg 11#5) = (⟨x, packed y, one⟩ : Point)
  root : (readFp2 t.mem ((finiteEntry s).reg 2#5 + 96#64)).bytes = packed y
  canonical : Crypto.BlsG2Neg.ValidCoordinate (packed y)

theorem WorkFrame.commit (work : WorkFrame (finiteEntry s) (finiteEntry s) a)
    (memory : CallerMemory s)
    (leave : ∀ p, ¬(callerOutput s).Contains p → t.mem.cells p = a.mem.cells p) : CommitFrame s t := by
  constructor
  · intro p inSaved
    rw [leave p (fun h => memory.stackOutput p ⟨saved_in_caller_stack memory p inSaved, h⟩),
      work p (outside_saved memory (.inr inSaved)), (finite_entry_state s).2.2.2.2]
  · intro p away output
    rw [leave p output, work p (outside_saved memory (.inl away)), (finite_entry_state s).2.2.2.2]
    exact capture_preserves_outside _ p (saved_region_valid memory)
      (fun h => away (saved_in_caller_stack memory p h))

theorem OutputReady.commit (h : OutputReady base (finiteEntry s) a x y)
    (memory : CallerMemory s) (write : OutputWritable s)
    (run : Replay base a events (compared a)) : Committed base s (compared a) x y := by
  have access := (publish_access memory write).advance h.stable h.anchors
  obtain ⟨pc, kept, point, outside⟩ := access.copy_effect h.pc
  have output := h.anchors.output.trans (finite_entry_state s).2.2.1
  rw [output] at outside
  rw [output, h.anchors.stack, h.point] at point
  have stack := kept.stack.trans h.anchors.stack
  have header := kept.header.trans h.anchors.header
  have result := route_sign (published a)
  have last : Anchored (published a) (compared a) :=
    ⟨result.stack, result.input, result.output, result.header⟩
  have limits := caller_limits memory
  have equal : (published a).mem.read64 ((finiteEntry s).reg 2#5 + 384#64) =
      a.mem.read64 ((finiteEntry s).reg 2#5 + 384#64) := by
    apply read64_eq_of_cells
    intro i
    apply outside
    apply stack_output_disjoint memory
    all_goals rw [BitVec.add_assoc, ← BitVec.ofNat_add, limits.plus _ (by omega)]; omega
  have root : readFp2 (published a).mem ((finiteEntry s).reg 2#5 + 96#64) =
      readFp2 a.mem ((finiteEntry s).reg 2#5 + 96#64) := by
    apply limits.read 96 (by decide)
    intro p lower upper
    exact outside p (stack_output_disjoint memory (by omega) (by omega))
  refine ⟨?_, h.ready.advance run.stable, (h.anchors.trans kept).trans last, h.stable.trans run.stable,
    h.fixed.trans (run.fixed h.ready.image), h.work.commit memory ?_, ?_, ?_, h.canonical⟩
  · rw [compared, result.pc, pc, stack, header, finite_sign_word memory, equal, h.sign, signValue,
      BitVec.add_assoc]
    split <;> rfl
  · intro p away
    rw [compared, result.memory]
    exact outside p away
  · rw [compared, result.memory]; exact point
  · rw [compared, result.memory, root]; exact h.root

#print axioms WorkFrame.commit
#print axioms OutputReady.commit

end Crypto.BlsG2Uncompress.RISCV64
