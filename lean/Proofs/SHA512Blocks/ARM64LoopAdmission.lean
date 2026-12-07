import Proofs.SHA512Blocks.ARM64Operands
import Proofs.Poly1305.ARM64LinkedPermissions
import Proofs.SHA512OneShot.BlockSuffix

namespace Crypto.SHA512Blocks.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.SHA512Block.ARM64 (blockProgram compressorDigest compressorTraceCode compressorDigest_control hashAddress)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512OneShot (drop_block_cons)
open Crypto.SHA512OneShot.ARM64 (blockSetup blockSetup_effect blockLatch blockLatch_effect
  runBlock runBlock_tracePublic body_advances_input LoopInputs)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_permissions local_keeps_read)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

private theorem preserveRead {s t : Arm64.State} {image : Arm64.Program} {ops events}
    (path : Replay image s ops events t) (localOps : ops.all localInstruction = true)
    (p : Word) (n : Nat) (ok : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact ok
  | step _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at localOps
    exact ih localOps.2 (local_keeps_read _ localOps.1 _ p n ok)

private theorem preservePermissions {s t : Arm64.State} {image : Arm64.Program} {ops events}
    (path : Replay image s ops events t) (localOps : ops.all localInstruction = true) (p : Word) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at localOps
    exact (ih localOps.2).trans (local_permissions _ localOps.1 _ p)

private theorem preserveWrite {s t : Arm64.State} {image : Arm64.Program} {ops events}
    (path : Replay image s ops events t) (localOps : ops.all localInstruction = true)
    (p : Word) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, preservePermissions path localOps, ih]

private theorem carriesMemory {initial s t : Arm64.State} {args : Arguments} {image : Arm64.Program} {ops events}
    (path : Replay image s ops events t) (localOps : ops.all localInstruction = true)
    (old : BlockMemory initial args s.mem)
    (table : ∀ p, (constants initial).Contains p → t.mem.cells p = s.mem.cells p)
    (data : ∀ p, ((addresses initial).dataRegion args.count).Contains p → t.mem.cells p = s.mem.cells p)
    (geometry : EntryRanges (addresses initial) args.count (frame initial) (code initial) (constants initial) (link initial)) :
    BlockMemory initial args t.mem := by
  refine ⟨fun i => preserveRead path localOps _ _ (old.frameRead i), ?_,
    fun i => preserveRead path localOps _ _ (old.hashRead i), ?_,
    fun j h => preserveRead path localOps _ _ (old.dataRead j h),
    fun i => preserveRead path localOps _ _ (old.tableRead i), ?_, ?_⟩
  · intro i
    rw [preserveWrite path localOps]
    exact old.frameWrite i
  · intro i
    rw [preserveWrite path localOps]
    exact old.hashWrite i
  · intro i
    rw [← old.tableBytes i]
    apply read64_eq_of_cells
    intro j
    apply table
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ geometry.constantsValid _
      (by change 8 * i.val + j.val < 640; have := i.isLt; have := j.isLt; omega)
  · intro i
    have h := data _ (caller_region_contains_offset _ geometry.dataValid i.val i.isLt)
    change t.mem.cells ((addresses initial).data + BitVec.ofNat 64 i.val) = _ at h
    exact (read8_of_cell _ h).trans (old.dataBytes i)

private theorem nonzeroCount (n : Nat) (positive : 0 < n) (fits : n < 2^64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have value := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at value
  change n = 0 at value
  omega

private theorem forms :
    (blockSetup ++ compressorTraceCode ++ blockLatch).all localInstruction = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem nextSite {initial s : Arm64.State} {args : Arguments}
    (geometry : EntryRanges (addresses initial) args.count (frame initial) (code initial) (constants initial) (link initial))
    {i : Fin (argumentBlocks args).length} (site : BlockSite initial s args i.val)
    (text : (blockProgram initial.pc).CodeLoaded s.mem)
    (live : s.status = .Running) (n : Nat) (count : s.readReg64 .x2 = BitVec.ofNat 64 n + 1#64) :
    (runBlock s).status = .Running ∧ (runBlock s).readReg64 .x2 = BitVec.ofNat 64 n ∧
      (blockProgram initial.pc).CodeLoaded (runBlock s).mem ∧
      (0 < n → n < 2 ^ 64 → BlockSite initial (runBlock s) args (i.val + 1)) := by
  let block := (argumentBlocks args).get i
  let prep := runDecoded blockSetup s
  have ready := firstOperand_fromRanges geometry site
  obtain ⟨_, native, _, _, pos, nextText, _⟩ := runBlock_tracePublic block block ready ready site.pc site.pc text text
    live live ⟨rfl, rfl, rfl, rfl⟩ (BitVec.ofNat 64 n) count count
  have prepSP : prep.sp = s.sp := rfl
  have prepHash : hashAddress prep = hashAddress s := by rw [show prep = _ from blockSetup_effect s]; rfl
  have prepSource : prep.readReg64 .x1 = s.readReg64 .x1 := by rw [show prep = _ from blockSetup_effect s]; rfl
  have prepCount : prep.readReg64 .x2 = s.readReg64 .x2 := by rw [show prep = _ from blockSetup_effect s]; rfl
  have prepMem : prep.mem = s.mem := by rw [show prep = _ from blockSetup_effect s]; rfl
  have body := compressorDigest_control prep ready.compressor
  have latch := blockLatch_effect (compressorDigest prep) (BitVec.ofNat 64 n) (body.blocks.trans (prepCount.trans count))
  refine ⟨native.done_running, latch.count, nextText, ?_⟩
  intro positive fits
  have nz := nonzeroCount n positive fits
  have keeps := decoded_register_frame (fun r => r == 1) blockLatch (compressorDigest prep) (by decide +kernel)
  have noAccess (p : Word) (shared : (scope (addresses initial) args.count (frame initial) (code initial)
      (constants initial) (link initial)).shared p) :
      (runBlock s).mem.cells p = s.mem.cells p := by
    have never := geometry.immutable p shared
    have stack : 640 ≤ (p - prep.sp).toNat := by
      rw [prepSP, site.stack]
      exact caller_outside_delta _ geometry.frameValid p (fun h => never (.inr h))
    have hash : 64 ≤ (p - hashAddress prep).toNat := by
      rw [prepHash, site.hash]
      exact caller_outside_delta _ geometry.hashValid p (fun h => never (.inl h))
    have after : (runBlock s).mem = (compressorDigest prep).mem := latch.memory
    have cell : (compressorDigest prep).mem.cells p = prep.mem.cells p := body.preserved p stack hash
    exact (congrArg (fun m : Arm64.Memory => m.cells p) after).trans
      (cell.trans (congrArg (fun m : Arm64.Memory => m.cells p) prepMem))
  refine ⟨?_, latch.stack.trans (body.stack.trans (prepSP.trans site.stack)),
    latch.hash.trans (body.context.trans (prepHash.trans site.hash)), ?_, ?_⟩
  · exact pos.trans (by rw [if_neg nz])
  · have saved : (runBlock s).readReg64 .x1 = (compressorDigest prep).readReg64 .x1 :=
      keeps.regs 1 (by decide)
    rw [saved, body_advances_input prep ready.compressor, prepSource, site.source, BitVec.add_assoc,
      ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
    simp [Nat.mul_add]
  · exact carriesMemory native forms site.memory (fun p h => noAccess p (.inr (.inr (.inr (.inl h)))))
      (fun p h => noAccess p (.inl h)) geometry

set_option maxRecDepth 8192 in
private theorem suffixInputs {initial : Arm64.State} {args : Arguments}
    (geometry : EntryRanges (addresses initial) args.count (frame initial) (code initial) (constants initial) (link initial))
    (n k : Nat) (size : k + n = (argumentBlocks args).length)
    (s : Arm64.State) (live : s.status = .Running)
    (site : BlockSite initial s args k)
    (text : (blockProgram initial.pc).CodeLoaded s.mem)
    (count : s.readReg64 .x2 = BitVec.ofNat 64 n) :
    LoopInputs ((argumentBlocks args).drop k) s := by
  induction n generalizing k s with
  | zero =>
    have atEnd : k = (argumentBlocks args).length := by omega
    rw [atEnd, List.drop_length]
    trivial
  | succ n ih =>
    let blocks := argumentBlocks args
    have index : k < blocks.length := by change k + (n + 1) = blocks.length at size; omega
    let i : Fin blocks.length := ⟨k, index⟩
    have ready := firstOperand_fromRanges (i := i) geometry site
    have fits : blocks.length < 2 ^ 64 := by
      change (argumentBlocks args).length < _
      rw [length_args]
      exact args.count.isLt
    have sizeNext : k + 1 + n = blocks.length := by
      change k + (n + 1) = blocks.length at size
      omega
    have count' : s.readReg64 .x2 = BitVec.ofNat 64 n + 1#64 := by
      simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add] using count
    have after := nextSite (i := i) geometry site text live n count'
    change LoopInputs (blocks.drop i.val) s
    rw [drop_block_cons blocks i]
    by_cases empty : n = 0
    · subst n
      have stop : k + 1 = blocks.length := by omega
      refine ⟨ready, ?_⟩
      rw [show i.val + 1 = blocks.length from stop, List.drop_length]
      trivial
    · exact ⟨ready, ih (k + 1) sizeNext _ after.1 (after.2.2.2 (by omega) (by omega)) after.2.2.1 after.2.1⟩

set_option maxRecDepth 8192 in
theorem loopInputs_fromRanges (s : Arm64.State) (args : Arguments)
    (geometry : EntryRanges (addresses s) args.count (frame s) (code s) (constants s) (link s))
    (old : BlockMemory s args s.mem) (text : (blockProgram s.pc).CodeLoaded s.mem)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) (count : countValue s = args.count)
    (live : s.status = .Running) : LoopInputs (argumentBlocks args) (prepared s) := by
  by_cases zero : args.count = 0#64
  · have empty : argumentBlocks args = [] := by
      apply List.length_eq_zero_iff.mp
      simp [length_args, zero]
    rw [empty]
    trivial
  · have front := prepared_view s readable
    have atPC : (prepared s).pc = s.pc + 12#64 := by rw [front.cursor, count, if_neg zero]
    have source : (prepared s).readReg64 .x1 = (addresses s).data + BitVec.ofNat 64 (128 * 0) := by
      exact front.source.trans (BitVec.add_zero _).symm
    have mem : BlockMemory s args (prepared s).mem := front.memory.symm ▸ old
    have start : BlockSite s (prepared s) args 0 := ⟨atPC, front.stack, front.hash, source, mem⟩
    have codeLoaded : (blockProgram s.pc).CodeLoaded (prepared s).mem := front.memory.symm ▸ text
    have value : (prepared s).readReg64 .x2 = BitVec.ofNat 64 (argumentBlocks args).length := by
      rw [front.count, count, length_args, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simpa only [List.drop_zero] using suffixInputs geometry _ 0 (Nat.zero_add _) _ (front.status.trans live)
      start codeLoaded value

theorem loopInputs_fromMemory (s : Arm64.State) (args : Arguments)
    (geometry : EntryMemory (addresses s) args.count (frame s) (code s) (constants s) (link s))
    (old : BlockMemory s args s.mem) (text : (blockProgram s.pc).CodeLoaded s.mem)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) (count : countValue s = args.count)
    (live : s.status = .Running) : LoopInputs (argumentBlocks args) (prepared s) :=
  loopInputs_fromRanges s args (EntryRanges.ofAligned geometry) old text readable count live

end Crypto.SHA512Blocks.ARM64
