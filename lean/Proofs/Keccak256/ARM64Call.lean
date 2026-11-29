import Proofs.Keccak256.ARM64FullBlocks
import Proofs.Keccak256.ARM64Tail
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside writeWords_canRead
  writeWords_canWrite read64_eq_of_cells)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def frameBase (cpu : Arm64.State) : Address := cpu.sp - 400#64

def payloadStart (cpu : Arm64.State) (message : Crypto.Reference.ByteList) : Address :=
  cpu.readReg64 .x0 + BitVec.ofNat 64 message.offset

structure CallEntry (base : Address) (cpu : Arm64.State) (message : Crypto.Reference.ByteList) : Prop where
  pc : cpu.pc = base
  running : cpu.status = .Running
  input : EncodedByteList cpu.mem (cpu.readReg64 .x0) message
  fits : message.bytes.size < 2^64
  headerOffset : cpu.mem.canRead (cpu.readReg64 .x0 + 8#64) 8 = true
  headerCount : cpu.mem.canRead (cpu.readReg64 .x0 + 16#64) 8 = true
  stack : RoundAccess { cpu with sp := frameBase cpu }
  readable : ∀ start n, start + n ≤ message.bytes.size →
    cpu.mem.canRead (payloadStart cpu message + BitVec.ofNat 64 start) n = true
  inputOutside : ∀ i < message.bytes.size, OutsideFrameWords (frameBase cpu)
    (payloadStart cpu message + BitVec.ofNat 64 i)
  table : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x5c0#64) i.val) = RC[i].toBitVec
  tableRead : ∀ i : Fin ROUNDS, cpu.mem.canRead (wordAddress (base + 0x5c0#64) i.val) 8 = true
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8, OutsideFrameWords (frameBase cpu)
    (wordAddress (base + 0x5c0#64) i.val + BitVec.ofNat 64 k.val)
  output : ∀ i < 4, cpu.mem.canWrite (wordAddress (cpu.readReg64 .x1) i) 8 = true

def initializeCode : List Arm64.Instr := prologue ++ zeroStateCode

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem entry_exit_fragments :
    checkFragment 0 initializeCode = true ∧ checkFragment 0x5a0 returnCode = true := by decide +kernel

private theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runRoundCode (a ++ b) s = runRoundCode b (runRoundCode a s) := by
  simp only [runRoundCode, List.foldl_append]

private theorem lanes_of_memory (s t : Arm64.State)
    (same : ∀ i < 25, s.mem.read64 (wordAddress s.sp i) = t.mem.read64 (wordAddress t.sp i)) :
    lanes s = lanes t := by
  apply stateLane_ext
  intro i inside
  simp only [lanes, stateLane_ofLanes _ inside, readWord, same i inside]

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4100000 in
theorem initialize_call {base : Address} (cpu : Arm64.State) (message : Crypto.Reference.ByteList)
    (entry : CallEntry base cpu message) :
    let out := runRoundCode initializeCode cpu
    FullBlockEntry base (frameBase cpu) (payloadStart cpu message) (cpu.readReg64 .x1) (cpu.readReg64 .lr)
      message.bytes out 0 ∧ (∀ p, OutsideFrameWords (frameBase cpu) p → out.mem.cells p = cpu.mem.cells p) ∧
        AddressPath base cpu initializeCode := by
  let frame := frameBase cpu
  let input := payloadStart cpu message
  let prologueEnd := runRoundCode prologue cpu
  obtain ⟨atZero, stack, dataPtr, count, last, output, link, running, memory⟩ :=
    prologue_effect cpu entry.headerOffset entry.headerCount
  have safe : RoundAccess prologueEnd := entry.stack.rebase stack memory
  let out := runRoundCode zeroStateCode prologueEnd
  have init : out = (prologueEnd.setMem (writeWords cpu.mem frame (fun _ => 0#64) 25)).setPC
      (prologueEnd.pc + 52#64) := by
    have result := zero_region_effect prologueEnd safe 0 12 (by decide)
    have start : wordAddress prologueEnd.sp 0 = frame := by
      rw [wordAddress, stack, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      rfl
    rw [start, memory] at result
    exact result
  have endMem : out.mem = writeWords cpu.mem frame (fun _ => 0#64) 25 := by rw [init]; rfl
  have endStack : out.sp = frame := by rw [init]; exact stack
  have keep (p : Address) (outside : OutsideFrameWords frame p) : out.mem.cells p = cpu.mem.cells p := by
    rw [endMem]
    exact writeWords_outside _ _ _ 25 _ (Nat.le_trans (by decide) (afterRegion outside))
  have registers (r : Arm64.Reg) : out.readReg64 r = prologueEnd.readReg64 r := by
    rw [init]
    cases prologueEnd; cases r <;> rfl
  have live : out.status = .Running := by rw [init]; exact running.trans entry.running
  have path : AddressPath base cpu initializeCode :=
    fragment_path (checked_fragment entry_exit_fragments.1) (by simpa using entry.pc)
      (by rw [initializeCode, run_append]; exact live)
  refine ⟨?_, by rw [initializeCode, run_append]; exact keep, path⟩
  simp only [initializeCode, run_append]
  change FullBlockEntry base frame input (cpu.readReg64 .x1) (cpu.readReg64 .lr) message.bytes out 0
  refine ⟨?_, endStack, ?_, ?_, ?_, ?_, (registers _).trans last, (registers _).trans output,
    (registers _).trans link, ?_, ?_, entry.inputOutside, ?_, ?_, entry.tableOutside, ?_⟩
  · rw [init]
    change prologueEnd.pc + 52#64 = base + 0x48#64
    rw [atZero, entry.pc, BitVec.add_assoc]
    rfl
  · rw [init]
    exact running.trans entry.running
  · refine ⟨?_, ?_, ?_⟩
    · have aligned := safe.aligned
      change (prologueEnd.sp &&& 15#64 == 0#64) = true at aligned
      rw [stack] at aligned
      simpa only [Arm64.State.spAligned, endStack] using aligned
    · intro i hi
      rw [endMem, endStack]
      exact writeWords_canRead _ _ _ _ _ _ (entry.stack.readable i hi)
    · intro i hi
      rw [endMem, endStack, writeWords_canWrite]
      exact entry.stack.writable i hi
  · rw [registers, dataPtr, entry.input.offset]
    simp [input, payloadStart]
  · rw [registers, count, entry.input.count]
    rfl
  · intro off bounded
    unfold Arm64.Memory.read8
    rw [keep _ (entry.inputOutside off bounded)]
    have encoded := entry.input.bytes ⟨off, bounded⟩
    unfold payloadStart at *
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [getElem!_pos message.bytes off bounded] at encoded
    simpa only [byteAtOrZero, dif_pos bounded] using encoded
  · intro start n cap
    rw [endMem]
    exact writeWords_canRead _ _ _ _ _ _ (entry.readable start n cap)
  · intro i
    rw [← entry.table i]
    exact read64_eq_of_cells _ (fun k => keep _ (entry.tableOutside i k))
  · intro i
    rw [canRead_cells_eq out.mem cpu.mem _ _ (fun k bound => keep _ (entry.tableOutside i ⟨k, bound⟩))]
    exact entry.tableRead i
  · rw [afterBlocks_zero]
    apply stateLane_ext
    intro i inside
    have cleared : out.mem.read64 (wordAddress out.sp i) = 0#64 := by
      rw [endMem, endStack]
      exact writeWords_word _ _ _ _ _ inside (by decide)
    have zero : State.zero = ofLanes (fun _ => 0) := rfl
    simp only [lanes, zero, stateLane_ofLanes _ inside, readWord, cleared]
    rfl

def finalBlockCode (code : List Arm64.Instr) (remaining : Nat) : List Arm64.Instr :=
  blockGuard ++ tailCode remaining ++ blockCode code

private theorem scratch_distance {frame p : Address} (outside : OutsideFrameWords frame p) :
    136 ≤ (p - (frame + 200#64)).toNat := by
  have apart := afterRegion outside
  change 136 ≤ (p - (frame + BitVec.ofNat 64 200)).toNat
  rw [copy_offset_distance _ _ 200 (by omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem run_final {base frame input output link : Address} {code : List Arm64.Instr}
    (identified : roundCode = some code) (cpu : Arm64.State) (message : ByteArray)
    (entry : FullBlockEntry base frame input output link message cpu (message.size / RATE_256)) :
    let out := runRoundCode (finalBlockCode code (message.size % RATE_256)) cpu
    out.pc = base + 0x5a0#64 ∧ out.sp = frame ∧ out.status = .Running ∧
      out.readReg64 .x1 = output ∧ out.readReg64 .lr = link ∧
      RoundAccess out ∧ lanes out = keccakF (beforeFinalPermutation message) ∧
      (∀ p, OutsideFrameWords frame p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (finalBlockCode code (message.size % RATE_256)) := by
  let remaining := message.size % RATE_256
  let start := RATE_256 * (message.size / RATE_256)
  have short : remaining < 136 := Nat.mod_lt _ (by decide)
  have divide : start + remaining = message.size := Nat.div_add_mod _ _
  have length : cpu.readReg64 .x3 = BitVec.ofNat 64 remaining := by
    rw [entry.length]
    congr 1
    omega
  let checked := runRoundCode blockGuard cpu
  have guard := entered_block_guard base cpu remaining entry.pc length (by omega)
  rw [if_neg (by omega : ¬136 ≤ remaining)] at guard
  have atTail : checked.pc = base + 0x50#64 := by rw [show checked = _ from guard]; rfl
  have memory : checked.mem = cpu.mem := by rw [show checked = _ from guard]; rfl
  have stack : checked.sp = frame := by rw [show checked = _ from guard]; exact entry.stack
  have keepReg (r : Arm64.Reg) : checked.readReg64 r = cpu.readReg64 r := by
    rw [show checked = _ from guard]
    cases cpu; cases r <;> rfl
  have status : checked.status = .Running := by rw [show checked = _ from guard]; exact entry.status
  have addr (i : Nat) : checked.readReg64 .x2 + BitVec.ofNat 64 i =
      input + BitVec.ofNat 64 (start + i) := by
    rw [keepReg, entry.pointer, BitVec.add_assoc, ← BitVec.ofNat_add]
  have readByte (i : Nat) (hi : i < 136) :
      checked.mem.canRead (checked.sp + 200#64 + BitVec.ofNat 64 i) 1 = true := by
    let slot := 25 + i / 8
    let k := i % 8
    have slotFit : slot < 50 := by dsimp [slot]; omega
    have bitFit : k < 8 := Nat.mod_lt _ (by decide)
    have atByte : wordAddress frame slot + BitVec.ofNat 64 k = frame + 200#64 + BitVec.ofNat 64 i := by
      simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [slot, k]
      omega
    rw [memory, stack, ← atByte]
    have safe := entry.access.readable slot slotFit
    rw [entry.stack] at safe
    interval_cases k <;>
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Bool.and_eq_true, Bool.and_true, BitVec.add_assoc, BitVec.add_zero] at safe ⊢ <;>
      tauto
  have writeByte (i : Nat) (hi : i < 136) :
      checked.mem.canWrite (checked.sp + 200#64 + BitVec.ofNat 64 i) 1 = true := by
    let slot := 25 + i / 8
    let k := i % 8
    have atByte : wordAddress frame slot + BitVec.ofNat 64 k = frame + 200#64 + BitVec.ofNat 64 i := by
      simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      dsimp [slot, k]
      omega
    rw [memory, stack, ← atByte]
    have safe := entry.access.writable slot (by dsimp [slot]; omega)
    rw [entry.stack] at safe
    have allowed := (allPerm_true_iff cpu.mem (fun p => p.w && !p.x) _ 8).mp safe k (Nat.mod_lt _ (by decide))
    apply (allPerm_true_iff cpu.mem (fun p => p.w && !p.x) _ 1).mpr
    intro j bound
    have zero : j = 0 := by omega
    subst j
    simpa using allowed
  have inputReady : TailEntry base checked message := by
    refine ⟨atTail, (keepReg _).trans length, entry.access.rebase (stack.trans entry.stack.symm) memory, ?_, ?_, ?_,
      writeByte, readByte⟩
    · intro i hi
      rw [addr, memory]
      exact entry.bytes _ (by omega)
    · intro i hi
      rw [addr, memory]
      exact entry.readable _ _ (by omega)
    · intro i hi
      rw [addr, stack]
      exact scratch_distance (entry.inputOutside _ (by omega))
  let padded := runRoundCode (tailCode remaining) checked
  obtain ⟨pad, tailPath⟩ := prepare_tail checked message inputReady status
  have paddedStack : padded.sp = frame := pad.stack.trans stack
  have outside (p : Address) (apart : OutsideFrameWords frame p) : padded.mem.cells p = cpu.mem.cells p := by
    rw [← memory]
    exact pad.outside p (by rw [stack]; exact scratch_distance apart)
  have access : RoundAccess padded := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Arm64.State.spAligned, paddedStack, entry.stack] using entry.access.aligned
    · intro i hi
      rw [pad.stack]
      exact pad.reads _ _ (inputReady.access.readable i hi)
    · intro i hi
      rw [pad.stack, pad.writes]
      exact inputReady.access.writable i hi
  have source : padded.readReg64 .x2 = frame + 200#64 := pad.source.trans (congrArg (· + 200#64) stack)
  have block : BlockEntry base padded (finalLane message) := by
    refine ⟨pad.pc, access, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have shift : wordAddress (frame + 200#64) i = wordAddress frame (25 + i) := by
        simp [wordAddress, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      rw [source, shift, ← paddedStack]
      exact access.readable _ (by omega)
    · rw [pad.source]
      exact pad.words
    · intro i hi k
      rw [source, paddedStack, wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add,
        show (200#64 : Address) = BitVec.ofNat 64 200 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      omega
    · intro i
      rw [canRead_cells_eq padded.mem cpu.mem _ _ (fun k inside => outside _ (entry.tableOutside i ⟨k, inside⟩))]
      exact entry.tableRead i
    · intro i
      rw [← entry.table i]
      exact read64_eq_of_cells _ (fun k => outside _ (entry.tableOutside i k))
    · rw [paddedStack]; exact entry.tableOutside
  obtain ⟨result, blockPath⟩ := run_block identified padded (finalLane message) block (pad.status.trans status)
  have guardPath : AddressPath base cpu blockGuard := fragment_path (checked_fragment guard_fragment) entry.pc status
  have path : AddressPath base cpu (finalBlockCode code remaining) := by
    unfold finalBlockCode
    refine (guardPath.append tailPath).append ?_
    rw [run_append]
    exact blockPath
  have before : lanes padded = lanes cpu := by
    apply lanes_of_memory
    intro i hi
    rw [paddedStack, entry.stack]
    apply read64_eq_of_cells
    intro k
    rw [← memory]
    apply pad.outside
    rw [stack]
    have below : 8 * i + k.val < 200 := by have := k.isLt; omega
    have far : 136 ≤ (wordAddress frame i + BitVec.ofNat 64 k.val - (frame + 200#64)).toNat := by
      rw [wordAddress_byte]
      change (136 : Nat) ≤ (frame + BitVec.ofNat 64 (8 * i + k.val) - (frame + BitVec.ofNat 64 200)).toNat
      rw [bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    exact far
  simp only [finalBlockCode, run_append]
  refine ⟨?_, result.stack.trans paddedStack, result.status.trans (pad.status.trans status),
    (result.output.trans (pad.kept _ (.inl rfl))).trans ((keepReg _).trans entry.output),
    (result.link.trans (pad.kept _ (.inr rfl))).trans ((keepReg _).trans entry.link), result.access, ?_, ?_, path⟩
  · rw [result.pc, pad.last, if_neg (by decide : (1#64 : Address) ≠ 0#64)]
    rfl
  · rw [result.state, before, entry.lanes, absorb_final_words]
  · intro p apart
    exact (result.external p (by rwa [paddedStack])).trans (outside p apart)

def callCode (code : List Arm64.Instr) (message : ByteArray) : List Arm64.Instr :=
  initializeCode ++ fullBlocksCode code (message.size / RATE_256) ++ finalBlockCode code (message.size % RATE_256) ++ returnCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem decoded_call_matches {base : Address} {code : List Arm64.Instr} (identified : roundCode = some code)
    (cpu : Arm64.State) (message : Crypto.Reference.ByteList) (entry : CallEntry base cpu message)
    (digestOutside : ∀ i : Fin 32, OutsideFrameWords (frameBase cpu)
      (cpu.readReg64 .x1 + BitVec.ofNat 64 i.val)) :
    let out := runRoundCode (callCode code message.bytes) cpu
    out.readReg64 .x0 = 0#64 ∧ out.sp = cpu.sp ∧ out.pc = cpu.readReg64 .lr ∧ out.status = .Running ∧
      memoryBytes32 out.mem (cpu.readReg64 .x1) = (keccak256 message.bytes).map UInt8.toBitVec ∧
      (∀ p, OutsideFrameWords (frameBase cpu) p → 32 ≤ (p - cpu.readReg64 .x1).toNat →
        out.mem.cells p = cpu.mem.cells p) ∧ AddressPath base cpu (callCode code message.bytes) := by
  obtain ⟨initial, firstFrame, entryPath⟩ := initialize_call cpu message entry
  obtain ⟨rest, loopFrame, loopPath⟩ := run_full_blocks identified _ message.bytes entry.fits initial
    (message.bytes.size / RATE_256) (Nat.le_refl _)
  obtain ⟨atExit, stack, status, output, link, frame, state, finalFrame, finalPath⟩ := run_final identified _ message.bytes rest
  let last := runRoundCode (finalBlockCode code (message.bytes.size % RATE_256))
    (runRoundCode (fullBlocksCode code (message.bytes.size / RATE_256)) (runRoundCode initializeCode cpu))
  have outside (p : Address) (apart : OutsideFrameWords (frameBase cpu) p) : last.mem.cells p = cpu.mem.cells p :=
    (finalFrame p apart).trans ((loopFrame p apart).trans (firstFrame p apart))
  have canWrite (i : Nat) (hi : i < 4) : last.mem.canWrite (wordAddress (last.readReg64 .x1) i) 8 = true := by
    rw [show last.readReg64 .x1 = _ from output]
    rw [canWrite_cells_eq last.mem cpu.mem _ _ (fun k bound => by
      rw [wordAddress_byte _ _ (⟨k, bound⟩ : Fin 8)]
      exact outside _ (digestOutside ⟨8 * i + k, by omega⟩))]
    exact entry.output i hi
  obtain ⟨pc, sp, running, success, digest⟩ := return_effect last frame canWrite
  have exitPath : AddressPath base last returnCode :=
    fragment_path (checked_fragment entry_exit_fragments.2) atExit (running.trans status)
  have path : AddressPath base cpu (callCode code message.bytes) := by
    unfold callCode
    refine ((entryPath.append loopPath).append ?_).append ?_
    · rw [run_append]; exact finalPath
    · simp only [run_append]; exact exitPath
  simp only [callCode, run_append]
  refine ⟨success, ?_, pc.trans link, running.trans status, ?_, ?_, path⟩
  · rw [sp, stack, frameBase, BitVec.sub_add_cancel]
  · rw [digest, show last.readReg64 .x1 = _ from output, reference_eq_squeeze]
    rw [← state, ← write_squeezed last.mem (cpu.readReg64 .x1) (lanes last)]
    have words := writeWords_congr last.mem (cpu.readReg64 .x1)
      (fun i => last.mem.read64 (wordAddress last.sp i))
      (fun i => (stateLane (lanes last) i).toBitVec) 4 (by
        intro i hi
        simp only [lanes, stateLane_ofLanes _ (by omega : i < 25), readWord, UInt64.toBitVec_ofBitVec])
    rw [words]
  · intro p apart exterior
    rw [digest, output, writeWords_outside _ _ _ 4 _ exterior]
    exact outside p apart

end Crypto.Keccak256.ARM64
