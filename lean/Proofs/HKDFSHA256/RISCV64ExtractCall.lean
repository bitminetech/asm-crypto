import Proofs.HKDFSHA256.RISCV64Extract
import Proofs.HMACSHA256.RISCV64EntryExecution

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice_inside stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (EntryCall EntryTrace routineAddress RoutineGrant ProgramExecution
  entryKeyInput entryMessageInput entryWorkspace entryFrame entryScratch entryScratchWritten entryMac
  frameSlot runOpsEvents aligned_link entry_scratch_written_slice entryStepBound PreservesPointers)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset memoryBytes32
  write64_cells_outside canRead_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)

def extractFrame (s : CPU) : Region := ⟨extractStack s, 16⟩

def extractCodeRegion (base : Addr) : Region := ⟨routineAddress base extract, extract.image.size⟩

/-- The caller supplies the full 912-byte nonoverlapping workspace. The
HMAC requirements are checked at the state produced by the decoded wrapper. -/
structure ExtractCall (base : Addr) (s : CPU) (salt ikm : ByteList)
    (saltExtent ikmExtent capacity : Nat) : Prop where
  pc : s.pc = routineAddress base extract
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackAvailable : 912 ≤ (s.reg 2#5).toNat
  linkAligned : (s.reg 1#5).toNat % 2 = 0
  read : s.mem.canRead (extractStack s) 8 = true
  write : s.mem.canWrite (extractStack s) 8 = true
  code : RoutineGrant base extract s.mem
  saltAway : (extractFrame s).Disjoint (entryKeyInput (extractCallee base s) saltExtent)
  ikmAway : (extractFrame s).Disjoint (entryMessageInput (extractCallee base s) ikmExtent)
  scratchAway : (extractFrame s).Disjoint (entryScratch (extractCallee base s) capacity)
  outputAway : (extractFrame s).Disjoint (entryMac (extractCallee base s))
  callee : EntryCall base (extractCallee base s) salt ikm saltExtent ikmExtent capacity

@[simp] theorem extractCallee_sp (base : Addr) (s : CPU) :
    (extractCallee base s).reg 2#5 = extractStack s := by
  simp (config := {decide := true}) [extractCallee, CPU.reg, CPU.put, CPU.write, extractStack]

@[simp] theorem extractCallee_link (base : Addr) (s : CPU) :
    (extractCallee base s).reg 1#5 = routineAddress base extract + 8#64 := by
  simp (config := {decide := true}) [extractCallee, CPU.reg, CPU.put, CPU.write]

theorem extractCallee_reg (base : Addr) (s : CPU) (r : Reg)
    (nonzero : r ≠ 0#5) (notLink : r ≠ 1#5) (notSp : r ≠ 2#5) :
    (extractCallee base s).reg r = s.reg r := by
  change (((s.put 2#5 (extractStack s)).put 1#5 (routineAddress base extract + 8#64)).write
    (s.mem.write64 (extractStack s) (s.reg 1#5))).reg r = _
  have nz : r ≠ 0 := nonzero
  simp only [reg_write, reg_put, nz, notLink, notSp, if_false]

private theorem extractReturn_reg (s : CPU) (r : Reg)
    (nonzero : r ≠ 0#5) (notLink : r ≠ 1#5) (notSp : r ≠ 2#5) :
    (extractReturn s).reg r = s.reg r := by
  change ((s.put 1#5 (s.mem.read64 (s.reg 2#5))).put 2#5 (s.reg 2#5 + 16#64)).reg r = _
  have nz : r ≠ 0 := nonzero
  simp only [reg_put, nz, notLink, notSp, if_false]

private theorem saved_word {base : Addr} (s : CPU) :
    ((extractCallee base s).mem).read64 (extractStack s) = s.reg 1#5 := by
  simpa [extractCallee, writeWords] using writeWords_word s.mem (extractStack s)
    (fun _ => s.reg 1#5) 1 0 (by decide) (by decide)

theorem extractSaved_frame {base : Addr} {s : CPU} (valid : (extractFrame s).Valid) {p : Addr}
    (off : ¬ (extractFrame s).Contains p) : (extractCallee base s).mem.cells p = s.mem.cells p :=
  write64_cells_outside _ _ _ _ ((by decide : 8 ≤ 16).trans (caller_outside_delta _ valid p off))

structure ExtractResult (base : Addr) (s out : CPU) (salt ikm : ByteList) (capacity : Nat)
    (protectedCells : Addr → Prop) : Prop where
  status : out.reg 10#5 = BitVec.ofNat 64 (hkdfExtract salt ikm capacity).status
  sp : out.reg 2#5 = s.reg 2#5
  link : out.pc = s.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  smallFrame : capacity < hmacScratchRequired ikm →
    ∀ p, protectedCells p → ¬ (extractFrame s).Contains p → ¬ (entryFrame (extractCallee base s)).Contains p →
      out.mem.cells p = s.mem.cells p
  mac : hmacScratchRequired ikm ≤ capacity →
    memoryBytes32 out.mem (s.reg 13#5) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 salt.bytes ikm.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired ikm ≤ capacity →
    EncodedByteList out.mem (s.reg 12#5 + 8#64) (hmacInner ikm (hmacKey salt) capacity)
  frame : hmacScratchRequired ikm ≤ capacity →
    ∀ p, protectedCells p → ¬ (extractFrame s).Contains p → ¬ (entryWorkspace (extractCallee base s)).Contains p →
      ¬ (⟨s.reg 12#5 + 8#64, 88 + ikm.bytes.size⟩ : Region).Contains p →
      ¬ (entryMac s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem extract_serial_with_pointers {base : Addr} {s : CPU} {salt ikm : ByteList} {saltExtent ikmExtent capacity : Nat}
    (call : ExtractCall base s salt ikm saltExtent ikmExtent capacity) :
    ∃ out middle callEvents,
      let entering := extractCallee base s
      let events := runOpsEvents extractEntryCode s ++ callEvents ++ runOpsEvents extractReturnCode middle
      ProgramExecution base s events out ∧ ExtractResult base s out salt ikm capacity (fun _ => True) ∧
      EntryTrace base entering salt ikm capacity callEvents ∧
      middle.reg 2#5 = extractStack s ∧ middle.pc = routineAddress base extract + 8#64 ∧
      callEvents.length ≤ entryStepBound salt.bytes.size ikm.bytes.size capacity ∧ PreservesPointers s out := by
  let entering := extractCallee base s
  have stackAvailable : 16 ≤ (s.reg 2#5).toNat := by have := call.stackAvailable; omega
  have valid : (extractFrame s).Valid := stackRegion_valid _ _ stackAvailable
  have aligned : (extractStack s).toNat % 8 = 0 := by
    have h := Crypto.HMACSHA256.stackRegion_aligned (s.reg 2#5) 16 call.stackAligned (by decide) stackAvailable
    change (extractStack s).toNat % 16 = 0 at h
    omega
  obtain ⟨middle, callEvents, hmacRun, bound, result, trace, pointers⟩ :=
    Crypto.HMACSHA256.RISCV64.entry_execution_with_pointers call.callee
  obtain ⟨status, stack, link, regs, output⟩ := result
  have stackAt : middle.reg 2#5 = extractStack s := stack.trans (extractCallee_sp base s)
  have linkAt : middle.pc = routineAddress base extract + 8#64 := link.trans (extractCallee_link base s)
  have disjoint : (extractFrame s).Disjoint (entryWorkspace entering) := by
    intro p h
    obtain ⟨saved, used⟩ := h
    have reserve := call.callee.resources.stackAvailable
    change 896 ≤ (entering.reg 2#5).toNat at reserve
    rw [show entering.reg 2#5 = extractStack s from extractCallee_sp base s] at reserve
    change (extractStack s).toNat ≤ p.toNat ∧ p.toNat < (extractStack s).toNat + 16 at saved
    change ((entering.reg 2#5) - 896#64).toNat ≤ p.toNat ∧
      p.toNat < ((entering.reg 2#5) - 896#64).toNat + 896 at used
    rw [show entering.reg 2#5 = extractStack s from extractCallee_sp base s] at used
    have ends := Crypto.HMACSHA256.frame_base_end (extractStack s) 896 reserve
    omega
  have keepSaved (p : Addr) (inside : (extractFrame s).Contains p) :
      middle.mem.cells p = entering.mem.cells p := by
    by_cases small : capacity < hmacScratchRequired ikm
    · have unchanged : ∀ p, ¬ (entryFrame entering).Contains p → middle.mem.cells p = entering.mem.cells p :=
        by simpa only [hmacSha256, if_pos small] using output
      apply unchanged
      intro hit
      exact disjoint p ⟨inside, regionSlice_inside _ 720 176
        (stackRegion_valid _ _ call.callee.resources.stackAvailable) (by change 720 + 176 ≤ 896; decide) p hit⟩
    · have enough := Nat.le_of_not_gt small
      simp only [hmacSha256, if_neg small, hmacInner_length] at output
      apply output.2.2 p
      · exact fun used => disjoint p ⟨inside, used⟩
      · intro used
        exact call.scratchAway p ⟨inside, regionSlice_inside (entryScratch entering capacity) 8
          (88 + ikm.bytes.size) call.callee.resources.scratchValid (by
            unfold hmacScratchRequired at enough
            change _ ≤ capacity
            omega) p (by simpa only [entry_scratch_written_slice _ capacity] using used)⟩
      · exact fun used => call.outputAway p ⟨inside, used⟩
  have retWord : middle.mem.read64 (extractStack s) = s.reg 1#5 := by
    rw [← saved_word (base := base) s]
    apply read64_eq_of_cells
    intro i
    exact keepSaved _ (caller_region_contains_offset (extractFrame s) valid i.val (by change i.val < 16; have := i.isLt; omega))
  have before := extract_prefix_fetched base s call.pc call.code aligned call.write
  have through := before.append hmacRun
  have codeAfter := call.code.preserved through
  have read : middle.mem.canRead (middle.reg 2#5) 8 = true := by
    rw [stackAt]
    exact (hmacRun.permissions _ _).2 (canRead_write64 _ _ _ _ _ call.read)
  have after := extract_suffix_fetched base middle linkAt codeAfter (stackAt.symm ▸ aligned) read
  let out := extractReturn middle
  have retAt : middle.mem.read64 (middle.reg 2#5) = s.reg 1#5 := by rw [stackAt, retWord]
  have restoredLink : out.reg 1#5 = s.reg 1#5 := by
    change ((middle.put 1#5 (middle.mem.read64 (middle.reg 2#5))).put 2#5
      (middle.reg 2#5 + 16#64)).reg 1#5 = _
    simpa (config := {decide := true}) only [reg_put, if_true, if_false] using retAt
  refine ⟨out, middle, callEvents, through.append after, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trace, stackAt, linkAt, bound, ?_⟩
  · exact (extractReturn_reg middle 10#5 (by decide) (by decide) (by decide)).trans status
  · change ((middle.put 1#5 (middle.mem.read64 (middle.reg 2#5))).put 2#5
      (middle.reg 2#5 + 16#64)).reg 2#5 = _
    simp (config := {decide := true}) only [reg_put, if_false, if_true]
    rw [stackAt, extractStack, BitVec.sub_add_cancel]
  · change middle.mem.read64 (middle.reg 2#5) &&& ~~~1#64 = s.reg 1#5
    rw [stackAt, retWord]
    exact aligned_link _ call.linkAligned
  · intro i
    let r := (frameSlot i.val).register
    have clean : ∀ j : Fin 13, (frameSlot j.val).register ≠ 0#5 ∧ (frameSlot j.val).register ≠ 2#5 :=
      by decide +kernel
    by_cases isLink : r = 1#5
    · change out.reg r = s.reg r
      rw [isLink]
      exact restoredLink
    have preserve := clean i
    exact (extractReturn_reg middle r preserve.1 isLink preserve.2).trans
      ((regs i).trans (extractCallee_reg base s r preserve.1 isLink preserve.2))
  · intro small p _ noFrame noNested
    simp only [hmacSha256, if_pos small] at output
    exact (output p noNested).trans (extractSaved_frame valid noFrame)
  · intro enough
    simp only [hmacSha256, if_neg (Nat.not_lt.mpr enough)] at output
    simpa only [extractCallee_reg base s 13#5 (by decide) (by decide) (by decide)] using output.1
  · intro enough
    simp only [hmacSha256, if_neg (Nat.not_lt.mpr enough)] at output
    simpa only [extractCallee_reg base s 12#5 (by decide) (by decide) (by decide)] using output.2.1
  · intro enough p _ noFrame noStack noScratch noMac
    simp only [hmacSha256, if_neg (Nat.not_lt.mpr enough), hmacInner_length] at output
    have keep := output.2.2 p noStack (by
      have count : 24 + (64 + ikm.bytes.size) = 88 + ikm.bytes.size := by omega
      simpa only [entryScratchWritten, count, extractCallee_reg base s 12#5 (by decide) (by decide) (by decide)] using noScratch) (by
      simpa only [entryMac, extractCallee_reg base s 13#5 (by decide) (by decide) (by decide)] using noMac)
    exact keep.trans (extractSaved_frame valid noFrame)

  · intro r reserved
    have legal : r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 2#5 := by
      rcases reserved with h | h <;> subst r <;> decide
    exact (extractReturn_reg middle r legal.1 legal.2.1 legal.2.2).trans
      ((pointers r reserved).trans (extractCallee_reg base s r legal.1 legal.2.1 legal.2.2))

theorem extract_serial {base : Addr} {s : CPU} {salt ikm : ByteList} {saltExtent ikmExtent capacity : Nat}
    (call : ExtractCall base s salt ikm saltExtent ikmExtent capacity) :
    ∃ out middle callEvents,
      let entering := extractCallee base s
      let events := runOpsEvents extractEntryCode s ++ callEvents ++ runOpsEvents extractReturnCode middle
      ProgramExecution base s events out ∧ ExtractResult base s out salt ikm capacity (fun _ => True) ∧
      EntryTrace base entering salt ikm capacity callEvents ∧
      middle.reg 2#5 = extractStack s ∧ middle.pc = routineAddress base extract + 8#64 ∧
      callEvents.length ≤ entryStepBound salt.bytes.size ikm.bytes.size capacity := by
  obtain ⟨out, middle, trace, ran, result, shape, sp, pc, bound, _⟩ := extract_serial_with_pointers call
  exact ⟨out, middle, trace, ran, result, shape, sp, pc, bound⟩

end Crypto.HKDFSHA256.RISCV64
