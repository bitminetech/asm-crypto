import Proofs.HKDFSHA256.ARM64Extract
import Proofs.HMACSHA256.ARM64Concurrency

namespace Crypto.HKDFSHA256.ARM64

open Crypto.HMACSHA256 (EncodedByteList)

open Crypto.Reference Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (Addr EntryCall NativeEnvironment NativeExecution ScopedPermissions
  entryWorkspace entryKeyInput entryMessage entryScratch entryMac entrySaved EntryResult entryBorrow
  routineAddress savedRegister writeWords writeWords_outside writeWords_word read64_eq_of_cells decodedEvents)

def extractFrame (s : Arm64.State) : Region := ⟨extractStack s, 16⟩

def extractCodeRegion (base : Addr) : Region := ⟨routineAddress base extract, extract.image.size⟩

/-- The HMAC caller contract is expressed over the private, decoded prologue
state. Its registers and memory are functions of the incoming state, and
the wrapper proof establishes that state before invoking the callee. -/
structure ExtractCall (base : Addr) (s : Arm64.State) (salt ikm : ByteList)
    (saltExtent ikmExtent capacity : Nat) : Prop where
  pc : s.pc = routineAddress base extract
  running : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  stackAvailable : 816 ≤ s.sp.toNat
  readFirst : s.mem.canRead (extractStack s) 8 = true
  readSecond : s.mem.canRead (extractStack s + 8#64) 8 = true
  writeFirst : s.mem.canWrite (extractStack s) 8 = true
  writeSecond : s.mem.canWrite (extractStack s + 8#64) 8 = true
  code : (extractProgram base).CodeLoaded s.mem
  saltAway : (extractFrame s).Disjoint (entryKeyInput (extractCallee base s) saltExtent)
  ikmAway : (extractFrame s).Disjoint (entryMessage (extractCallee base s) ikmExtent)
  scratchAway : (extractFrame s).Disjoint (entryScratch (extractCallee base s) capacity)
  outputAway : (extractFrame s).Disjoint (entryMac (extractCallee base s))
  callee : EntryCall base (extractCallee base s) salt ikm saltExtent ikmExtent capacity

private def frameWords (s : Arm64.State) (i : Nat) : Addr :=
  if i = 0 then s.readReg64 .x29 else s.readReg64 .lr

private theorem saved_as_words (s : Arm64.State) :
    extractSaved s = writeWords s.mem (extractStack s) (frameWords s) 2 := by
  simp [extractSaved, writeWords, frameWords]

private theorem extractSaved_frame {s : Arm64.State} (valid : (extractFrame s).Valid) {p : Addr}
    (off : ¬ (extractFrame s).Contains p) : (extractSaved s).cells p = s.mem.cells p := by
  rw [saved_as_words]
  exact writeWords_outside _ _ _ 2 _ (caller_outside_delta _ valid p off)

private theorem saved_words (s : Arm64.State) :
    (extractSaved s).read64 (extractStack s) = s.readReg64 .x29 ∧
      (extractSaved s).read64 (extractStack s + 8#64) = s.readReg64 .lr := by
  rw [saved_as_words]
  constructor
  · simpa [frameWords] using (writeWords_word s.mem (extractStack s) (frameWords s) 2 0 (by decide) (by decide))
  · simpa [frameWords] using (writeWords_word s.mem (extractStack s) (frameWords s) 2 1 (by decide) (by decide))

private theorem extractCallee_reg (base : Addr) (s : Arm64.State) (r : BitVec 5)
    (notFP : r ≠ 29#5) (notLR : r ≠ 30#5) :
    (extractCallee base s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [extractCallee, Arm64.Reg.x29, Arm64.Reg.lr, reg_write_gpr, notFP, notLR, Ne.symm notFP, Ne.symm notLR,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.State.setPC, Arm64.State.setMem]

private theorem extractReturn_reg (s : Arm64.State) (r : BitVec 5)
    (notFP : r ≠ 29#5) (notLR : r ≠ 30#5) :
    (extractReturn s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [extractReturn, Arm64.Reg.x29, Arm64.Reg.lr, reg_write_gpr, notFP, notLR, Ne.symm notFP, Ne.symm notLR,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.State.setPC, Arm64.State.setMem]

structure ExtractResult (base : Addr) (s out : Arm64.State) (salt ikm : ByteList) (capacity : Nat)
    (protectedCells : Addr → Prop) : Prop where
  status : out.readReg64 .x0 = BitVec.ofNat 64 (hkdfExtract salt ikm capacity).status
  sp : out.sp = s.sp
  link : out.pc = s.readReg64 .lr
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  smallFrame : capacity < hmacScratchRequired ikm →
    ∀ p, protectedCells p → ¬ (extractFrame s).Contains p → ¬ (entrySaved (extractCallee base s)).Contains p →
      out.mem.cells p = s.mem.cells p
  mac : hmacScratchRequired ikm ≤ capacity →
    memoryBytes32 out.mem (s.readReg64 .x3) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 salt.bytes ikm.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired ikm ≤ capacity →
    EncodedByteList out.mem (s.readReg64 .x2 + 8#64) (hmacInner ikm (hmacKey salt) capacity)
  frame : ∀ p, protectedCells p → ¬ (extractFrame s).Contains p → ¬ (entryWorkspace (extractCallee base s)).Contains p →
    ¬ (⟨s.readReg64 .x2 + 8#64, 88 + ikm.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem extract_serial {base : Addr} {s : Arm64.State} {salt ikm : ByteList}
    {saltExtent ikmExtent capacity : Nat} (call : ExtractCall base s salt ikm saltExtent ikmExtent capacity) :
    ∃ out middle callEvents,
      let events := decodedEvents extractEntryCode s ++ (callEvents ++ decodedEvents extractReturnCode middle)
      NativeExecution base s events out ∧ ExtractResult base s out salt ikm capacity (fun _ => True) ∧
      Crypto.HMACSHA256.ARM64.EntryTrace base (extractCallee base s) salt ikm capacity callEvents ∧
      middle.sp = extractStack s ∧ middle.pc = routineAddress base extract + 12#64 ∧
      middle.mem.read64 (middle.sp + 8#64) = s.readReg64 .lr ∧ middle.status = .Running ∧
      middle.spAligned = true ∧ middle.mem.canRead middle.sp 8 = true ∧
      middle.mem.canRead (middle.sp + 8#64) 8 = true := by
  let entering := extractCallee base s
  have frameAvailable : 16 ≤ s.sp.toNat := by have := call.stackAvailable; omega
  have frameValid : (extractFrame s).Valid := stackRegion_valid s.sp 16 frameAvailable
  have stackAligned : (extractStack s).toNat % 16 = 0 :=
    Crypto.HMACSHA256.stackRegion_aligned s.sp 16 call.stackAligned (by decide) frameAvailable
  obtain ⟨middle, callEvents, executed, result, trace⟩ :=
    Crypto.HMACSHA256.ARM64.entry_execution_from_caller base entering salt ikm saltExtent ikmExtent capacity
      call.callee.keyLayout call.callee.messageLayout call.callee.keyAccessible call.callee.messageAccessible
      call.callee.keySize call.callee.keyLength call.callee.messageLength call.callee.keyValueAt call.callee.messageAt
      call.callee.capacityAt call.callee.capacityMinimum call.callee.capacityBound call.callee.resources call.callee.code
      call.callee.pc call.callee.live
  have frameOverWorkspace : (extractFrame s).Disjoint (entryWorkspace entering) := by
    have spEnd := Crypto.HMACSHA256.frame_base_end (extractStack s) 800 call.callee.resources.available
    intro p h
    obtain ⟨wrapper, nested⟩ := h
    change (extractStack s).toNat ≤ p.toNat ∧ p.toNat < (extractStack s).toNat + 16 at wrapper
    change ((extractStack s) - 800#64).toNat ≤ p.toNat ∧
      p.toNat < ((extractStack s) - 800#64).toNat + 800 at nested
    omega
  have savedUntouched (p : Addr) (present : (extractFrame s).Contains p) :
      middle.mem.cells p = (extractSaved s).cells p := by
    by_cases enough : hmacScratchRequired ikm ≤ capacity
    · apply result.frame p
      · exact fun nested => frameOverWorkspace p ⟨present, nested⟩
      · intro written
        apply call.scratchAway p
        refine ⟨present, ?_⟩
        apply regionSlice_inside (entryScratch entering capacity) 8 (88 + ikm.bytes.size)
          call.callee.resources.scratchValid
        · unfold hmacScratchRequired at enough
          change _ ≤ capacity
          omega
        · exact written
      · exact fun mac => call.outputAway p ⟨present, mac⟩
    · apply result.smallFrame (Nat.lt_of_not_ge enough) p
      intro spilled
      apply frameOverWorkspace p
      refine ⟨present, ?_⟩
      change ((extractStack s) - 160#64).toNat ≤ p.toNat ∧
        p.toNat < ((extractStack s) - 160#64).toNat + 96 at spilled
      change ((extractStack s) - 800#64).toNat ≤ p.toNat ∧
        p.toNat < ((extractStack s) - 800#64).toNat + 800
      have available := call.callee.resources.available
      change 800 ≤ (extractStack s).toNat at available
      have spillEnd := Crypto.HMACSHA256.frame_base_end (extractStack s) 160 (by omega)
      have stackEnd := Crypto.HMACSHA256.frame_base_end (extractStack s) 800 available
      omega
  have firstRead : middle.mem.canRead middle.sp 8 = true := by
    rw [result.sp]
    exact executed.grants.read _ _ (canRead_write64 _ _ _ _ _
      (canRead_write64 _ _ _ _ _ call.readFirst))
  have secondRead : middle.mem.canRead (middle.sp + 8#64) 8 = true := by
    rw [result.sp]
    exact executed.grants.read _ _ (canRead_write64 _ _ _ _ _
      (canRead_write64 _ _ _ _ _ call.readSecond))
  have loaded : (extractProgram base).CodeLoaded entering.mem := by
    apply codeLoaded_writeSized (codeLoaded_writeSized call.code .X64 _ _ call.writeFirst) .X64
    rw [canWrite_writeSized]
    exact call.writeSecond
  have prefixRun := extract_prefix_fetched base s call.pc call.running call.code
    (by simp [Arm64.State.spAligned, Crypto.HMACSHA256.ARM64.stack_mask _ call.stackAligned])
    (Crypto.HMACSHA256.ARM64.stack_mask _ stackAligned) call.writeFirst call.writeSecond
  have middleAligned : middle.spAligned = true := by
    have sp : middle.sp = extractStack s := result.sp
    rw [Arm64.State.spAligned, sp, Crypto.HMACSHA256.ARM64.stack_mask _ stackAligned]
    rfl
  have suffixRun := extract_suffix_fetched base middle result.link result.live
    (executed.keeps_code _ loaded) middleAligned firstRead secondRead
  let out := extractReturn middle
  have word (off : Nat) (fits : off + 8 ≤ 16) :
      middle.mem.read64 (extractStack s + BitVec.ofNat 64 off) =
      (extractSaved s).read64 (extractStack s + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact savedUntouched _ (caller_region_contains_offset (extractFrame s) frameValid
      (off + i.val) (by change off + i.val < 16; have := i.isLt; omega))
  have firstWord : middle.mem.read64 (extractStack s) = (extractSaved s).read64 (extractStack s) := by
    simpa using word 0 (by decide)
  have savedFP := firstWord.trans (saved_words s).1
  have savedLR := (word 8 (by decide)).trans (saved_words s).2
  have returnAddress : middle.mem.read64 (middle.sp + 8#64) = s.readReg64 .lr := by
    rw [result.sp]
    exact savedLR
  refine ⟨out, middle, callEvents, prefixRun.append ((executed.native_execution result.live).append suffixRun),
    ⟨?_, ?_, returnAddress, result.live, ?_, ?_, ?_, ?_, ?_⟩, trace, result.sp, result.link,
    returnAddress, result.live, middleAligned, firstRead, secondRead⟩
  · exact (extractReturn_reg middle 0 (by decide) (by decide)).trans result.status
  · change middle.sp + 16#64 = s.sp
    rw [result.sp]
    exact BitVec.sub_add_cancel s.sp 16#64
  · intro i
    by_cases fp : i.val = 0
    · simp only [savedRegister, fp, if_true]
      change middle.mem.read64 middle.sp = _
      rw [result.sp]
      exact savedFP
    by_cases lr : i.val = 1
    · simp only [savedRegister, fp, lr, if_false, if_true]
      change middle.mem.read64 (middle.sp + 8#64) = _
      rw [result.sp]
      exact savedLR
    let r := BitVec.ofNat 5 (17 + i.val)
    have idx : r.toNat = 17 + i.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    have notFP : r ≠ 29#5 := by
      intro h
      rw [h] at idx
      change 29 = _ at idx
      have := i.isLt
      omega
    have notLR : r ≠ 30#5 := by
      intro h
      rw [h] at idx
      change 30 = _ at idx
      have := i.isLt
      omega
    have register : savedRegister i.val = .gpr r := by simp only [savedRegister, fp, lr, if_false, r]
    have carried := result.saved i
    rw [register] at carried ⊢
    exact (extractReturn_reg middle r notFP notLR).trans
      (carried.trans (extractCallee_reg base s r notFP notLR))
  · intro small p _ noFrame noSpill
    exact (result.smallFrame small p noSpill).trans (extractSaved_frame frameValid noFrame)
  · intro enough
    simpa only [extractCallee_reg base s 3 (by decide) (by decide)] using result.mac enough
  · intro enough
    simpa only [extractCallee_reg base s 2 (by decide) (by decide)] using result.scratch enough
  · intro p _ noFrame noStack noScratch noMac
    have keep := result.frame p noStack (by
      simpa only [extractCallee_reg base s 2 (by decide) (by decide)] using noScratch) (by
      simpa only [entryMac, extractCallee_reg base s 3 (by decide) (by decide)] using noMac)
    exact keep.trans (extractSaved_frame frameValid noFrame)

end Crypto.HKDFSHA256.ARM64
