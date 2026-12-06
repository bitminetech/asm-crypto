import Proofs.BlsG2Double.ARMStart
import Proofs.BlsG2Double.ARMSelectPath
import Proofs.BlsG2Double.ARMZero
import Proofs.BlsG2Double.Output

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.BlsG1Double (Operand selectMemory)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_inside slice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_canRead writeWords_outside)

def tested (s : Arm64.State) := runDecoded zeroTest s
def atSelect (s : Arm64.State) := runDecoded selectArgs (tested s)
def emitted (s : Arm64.State) := runDecoded (pairs 18) (atSelect s)

theorem scan_rights {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356) :
    ZeroReads s := by
  have reads := read_operand c atTail.context (.input 2)
  have address : (operandRegion (layout c.cpu) (.input 2)).base = s.readReg64 .x20+192#64 := by
    rw [atTail.pointers.src]
    rfl
  rw [address] at reads
  exact reads

private theorem computed_slice (s : Arm64.State) :
    (copiedRegion (computedBase (layout s)) 36) = slice (workRegion (layout s)) 672 288 := rfl

theorem selection_rights {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356) :
    SelectionRights (atSelect s) := by
  have zero : Zeroed s (tested s) := zero_effect s (scan_rights c atTail)
  have ready : PreparedSelection (tested s) (atSelect s) := select_addresses (tested s)
  have src : original (atSelect s) = (layout c.cpu).source :=
    ready.original.trans (zero.input.trans atTail.pointers.src)
  have dst : target (atSelect s) = (layout c.cpu).destination :=
    ready.target.trans (zero.output.trans atTail.pointers.dst)
  have cmp : computed (atSelect s) = computedBase (layout c.cpu) := by
    change computed (atSelect s) = (layout c.cpu).work + 672#64
    rw [ready.computed, show (tested s).sp = s.sp from zero.stack, atTail.pointers.work]
  have mem : (atSelect s).mem = s.mem := ready.memory.trans zero.memory
  have cmpValid : (copiedRegion (computedBase (layout c.cpu)) 36).Valid := by
    rw [computed_slice]
    exact slice_valid _ _ _ (layout_valid c).work (by change 960 ≤ 960; decide) (by decide)
  have cmpInside (a : Word) (inCmp : (copiedRegion (computedBase (layout c.cpu)) 36).Contains a) :
      (stackRegion c.cpu).Contains a := by
    rw [computed_slice] at inCmp
    exact work_inside c a (slice_inside _ _ _ (layout_valid c).work (by change 960 ≤ 960; decide)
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
    exact caller_region_read _ _ c.sourceValid c.readSource _ _ (by change _ ≤ 288; have := i.isLt; omega)
  · intro i
    rw [cmp, mem]
    apply atTail.context.readable
    exact caller_region_read _ _ cmpValid (fun p hit => c.readStack p (cmpInside p hit)) _ _
      (by change _ ≤ 288; have := i.isLt; omega)
  · intro i
    rw [dst, mem]
    apply atTail.context.writable
    exact caller_region_write _ _ c.outputValid c.writeOutput _ _ (by change _ ≤ 288; have := i.isLt; omega)

structure Emission (l : Layout) (s t : Arm64.State) : Prop where
  memory : t.mem = selectMemory s.mem l.destination l.source (computedBase l) (zeroPair (inputValue l s.mem 2)) 36
  stack : t.sp = s.sp
  running : t.status = s.status
  pc : t.pc = s.pc + 128#64

theorem emission {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356) :
    Emission (layout c.cpu) s (emitted s) := by
  have zero : Zeroed s (tested s) := zero_effect s (scan_rights c atTail)
  have ready : PreparedSelection (tested s) (atSelect s) := select_addresses (tested s)
  have prep : PreparedSelection (tested s) (atSelect s) := ready
  have done : Selected (atSelect s) (emitted s) 18 :=
    selection _ (selection_rights c atTail) prep.counter 18 (by decide)
  refine ⟨?_, done.sp.trans (ready.sp.trans zero.stack), done.live.trans (ready.live.trans zero.status), ?_⟩
  · have predicate : (tested s).pstate.z = zeroPair (inputValue (layout c.cpu) s.mem 2) := by
      rw [zero.zero, atTail.pointers.src]
      rfl
    rw [done.memory, prep.memory, zero.memory, prep.original, zero.input, atTail.pointers.src,
      prep.computed, zero.stack, atTail.pointers.work, prep.target, zero.output, atTail.pointers.dst,
      prep.flag, predicate]
    rfl
  · rw [done.pc, if_pos rfl, prep.pc, zero.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem emission_path {base : Word} (c : Invocation base) {s : Arm64.State}
    (atTail : AtWrapper base c.cpu s 356) :
    ∃ events, LinkedExecution base s events (emitted s) ∧ ImagesLoaded base (emitted s) ∧
      ∃ before middle after,
        Replay (Image.wrapper.program base) s zeroTest before (tested s) ∧
        Replay (Image.wrapper.program base) (tested s) selectArgs middle (atSelect s) ∧
        SelectionRoute base (atSelect s) 18 after ∧
        events = before ++ middle ++ after := by
  have zero : Zeroed s (tested s) := zero_effect s (scan_rights c atTail)
  have prep : PreparedSelection (tested s) (atSelect s) := select_addresses (tested s)
  have done := emission c atTail
  obtain ⟨before, first⟩ := fragment_replay scalar_fragments.2.1 atTail.pc (atTail.code .wrapper)
    (zero.status.trans atTail.live)
  have firstAllowed := checkStraightLine_permitted scalar_fragments.2.1
  have testPath := replay_linked (routine := .wrapper) first firstAllowed
  have testCode := testPath.keeps_code atTail.code
  have testPC : (tested s).pc = base + BitVec.ofNat 64 440 := by
    rw [zero.pc, atTail.pc, BitVec.add_assoc]; rfl
  obtain ⟨middle, second⟩ := fragment_replay scalar_fragments.2.2.1 testPC (testCode .wrapper)
    (prep.live.trans (zero.status.trans atTail.live))
  have secondAllowed := checkStraightLine_permitted scalar_fragments.2.2.1
  have setupPath := replay_linked (routine := .wrapper) second secondAllowed
  have prepCode := setupPath.keeps_code testCode
  have prepPC : (atSelect s).pc = base + BitVec.ofNat 64 456 := by
    rw [prep.pc, testPC, BitVec.add_assoc]; rfl
  obtain ⟨after, path, route⟩ := selection_path (atSelect s) (selection_rights c atTail) prep.counter
    prepPC (prep.live.trans (zero.status.trans atTail.live)) prepCode 18 (by decide)
  exact ⟨_, (testPath.append setupPath).append path, path.keeps_code prepCode, _, _, _, first, second, route, rfl⟩

end Crypto.BlsG2Double.ARM64
