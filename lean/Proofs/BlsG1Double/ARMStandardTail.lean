import Proofs.BlsG1Double.ARMStandardStart
import Proofs.BlsG1Double.ARMStandardSelectAll
import Proofs.BlsG1Double.Output

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Double.Standard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_inside slice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_canRead writeWords_outside)

def tested (s : Arm64.State) := runDecoded zeroTest s
def atSelect (s : Arm64.State) := runDecoded selectArgs (tested s)
def emitted (s : Arm64.State) := runDecoded select (atSelect s)

theorem scan_rights {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 376) :
    TableReads s.mem (s.readReg64 .x20 + 96#64) := by
  have reads := read_operand c atTail.context (.input 2)
  have address : (Operand.input 2 |>.region (layout c.cpu)).base = s.readReg64 .x20+96#64 := by
    rw [atTail.pointers.src]
    rfl
  rw [address] at reads
  have first := reads 0
  change s.mem.canRead (s.readReg64 .x20 + 96#64 + 0#64) 8 = true at first
  rw [BitVec.add_zero] at first
  exact ⟨first, reads 1, reads 2, reads 3, reads 4, reads 5⟩

private theorem computed_slice (s : Arm64.State) :
    (copiedRegion (computedBase (layout s)) 18) = slice (workRegion (layout s)) 336 144 := rfl

theorem selection_rights {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 376) :
    SelectionRights (atSelect s) := by
  have zero : Zeroed s (tested s) := zero_effect s (scan_rights c atTail)
  have ready : PreparedSelection (tested s) (atSelect s) := select_addresses (tested s)
  have src : original (atSelect s) = (layout c.cpu).source :=
    ready.original.trans (zero.input.trans atTail.pointers.src)
  have dst : target (atSelect s) = (layout c.cpu).destination :=
    ready.target.trans (zero.output.trans atTail.pointers.dst)
  have cmp : computed (atSelect s) = computedBase (layout c.cpu) := by
    change computed (atSelect s) = (layout c.cpu).work + 336#64
    rw [ready.computed, show (tested s).sp = s.sp from zero.stack, atTail.pointers.work]
  have mem : (atSelect s).mem = s.mem := ready.memory.trans zero.memory
  have cmpValid : (copiedRegion (computedBase (layout c.cpu)) 18).Valid := by
    rw [computed_slice]
    exact slice_valid _ _ _ (layout_valid c).work (by change 480 ≤ 480; decide) (by decide)
  have cmpInside (a : Word) (inCmp : (copiedRegion (computedBase (layout c.cpu)) 18).Contains a) :
      (stackRegion c.cpu).Contains a := by
    rw [computed_slice] at inCmp
    exact work_inside c a (slice_inside _ _ _ (layout_valid c).work (by change 480 ≤ 480; decide)
      (by decide) a inCmp)
  refine ⟨src.symm ▸ c.sourceValid, cmp.symm ▸ cmpValid, dst.symm ▸ c.outputValid,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [src, dst]
    exact c.aliases
  · rw [cmp, dst]
    exact fun p hit => c.stackOutput p ⟨cmpInside p hit.2, hit.1⟩
  · intro i
    rw [src, mem]
    apply atTail.context.readable
    exact caller_region_read _ _ c.sourceValid c.readSource _ _ (by change _ ≤ 144; have := i.isLt; omega)
  · intro i
    rw [cmp, mem]
    apply atTail.context.readable
    exact caller_region_read _ _ cmpValid (fun p hit => c.readStack p (cmpInside p hit)) _ _
      (by change _ ≤ 144; have := i.isLt; omega)
  · intro i
    rw [dst, mem]
    apply atTail.context.writable
    exact caller_region_write _ _ c.outputValid c.writeOutput _ _ (by change _ ≤ 144; have := i.isLt; omega)

structure Emission (l : Layout) (s t : Arm64.State) : Prop where
  memory : t.mem = selectMemory s.mem l.destination l.source (computedBase l) (inputValue l s.mem 2 == 0) 18
  stack : t.sp = s.sp
  running : t.status = s.status
  pc : t.pc = s.pc + 240#64

theorem emission {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 376) :
    Emission (layout c.cpu) s (emitted s) := by
  have zero : Zeroed s (tested s) := zero_effect s (scan_rights c atTail)
  have ready : PreparedSelection (tested s) (atSelect s) := select_addresses (tested s)
  have prep : PreparedSelection (tested s) (atSelect s) := ready
  have done : Selected (atSelect s) (emitted s) 9 := by
    unfold emitted
    rw [select_pairs]
    exact selection _ (selection_rights c atTail) 9 (by decide)
  refine ⟨?_, done.sp.trans (ready.sp.trans zero.stack), done.live.trans (ready.live.trans zero.status), ?_⟩
  · have predicate : (tested s).pstate.z = (inputValue (layout c.cpu) s.mem 2 == 0) := by
      rw [zero.zero, atTail.pointers.src]
      rfl
    rw [done.memory, prep.memory, zero.memory, prep.original, zero.input, atTail.pointers.src,
      prep.computed, zero.stack, atTail.pointers.work, prep.target, zero.output, atTail.pointers.dst,
      prep.flag, predicate]
    rfl
  · rw [done.pc, prep.pc, zero.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem emission_path {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 376) :
    ∃ events, LinkedExecution base s events (emitted s) ∧ ImagesLoaded base (emitted s) ∧
      ∃ before middle after,
        Replay (Image.wrapper.program base) s zeroTest before (tested s) ∧
        Replay (Image.wrapper.program base) (tested s) selectArgs middle (atSelect s) ∧
        Replay (Image.wrapper.program base) (atSelect s) select after (emitted s) ∧
        events = before ++ middle ++ after := by
  have zero : Zeroed s (tested s) := zero_effect s (scan_rights c atTail)
  have prep : PreparedSelection (tested s) (atSelect s) := select_addresses (tested s)
  have done := emission c atTail
  obtain ⟨before, first⟩ := fragment_replay scalar_fragments.2.1 atTail.pc (atTail.code .wrapper)
    (zero.status.trans atTail.live)
  have firstAllowed := checkStraightLine_permitted scalar_fragments.2.1
  have testCode := loaded_after_replay first firstAllowed atTail.code
  have testPC : (tested s).pc = base + BitVec.ofNat 64 424 := by
    rw [zero.pc, atTail.pc, BitVec.add_assoc]; rfl
  obtain ⟨middle, second⟩ := fragment_replay scalar_fragments.2.2.1 testPC (testCode .wrapper)
    (prep.live.trans (zero.status.trans atTail.live))
  have secondAllowed := checkStraightLine_permitted scalar_fragments.2.2.1
  have prepCode := loaded_after_replay second secondAllowed testCode
  have prepPC : (atSelect s).pc = base + BitVec.ofNat 64 436 := by
    rw [prep.pc, testPC, BitVec.add_assoc]; rfl
  obtain ⟨after, third⟩ := fragment_replay scalar_fragments.2.2.2.1 prepPC (prepCode .wrapper)
    (done.running.trans atTail.live)
  have thirdAllowed := checkStraightLine_permitted scalar_fragments.2.2.2.1
  exact ⟨_, ((replay_linked (routine := .wrapper) first firstAllowed).append
      (replay_linked (routine := .wrapper) second secondAllowed)).append
      (replay_linked (routine := .wrapper) third thirdAllowed),
    loaded_after_replay third thirdAllowed prepCode, _, _, _, first, second, third, rfl⟩

end Crypto.BlsG1Double.Standard.ARM64
