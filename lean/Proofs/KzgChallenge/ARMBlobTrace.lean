import Proofs.KzgChallenge.ARMBlobLoop

namespace Crypto.Kzg.Challenge.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction)

local notation "execute" => Arm64.execInstWithSvc Arm64.noSyscalls

private def copyLoad : Arm64.Instr := .ldp .W64 false .x13 .x14 (.PostIndex .x11 16)
private def copyStore : Arm64.Instr := .stp .W64 .x13 .x14 (.PostIndex .x10 16)
private def copyDecrease : Arm64.Instr := .addSubImm .W64 .SUBS .x12 .x12 1 false
private def copyBranch : Arm64.Instr := .bCond .NE (-12#64)

private theorem fetch_site {image : Image} {base : BitVec 64} {s : Arm64.State}
    {offset : Nat} {instruction : Arm64.Instr} (pc : s.pc = base + BitVec.ofNat 64 offset)
    (small : offset < 2 ^ 64) (decoded : decodeAt image.linked offset = some instruction) :
    (codeAt image.linked base).fetch s.pc = some instruction := by
  change (((codeAt image.linked base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
  rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact decoded

private theorem load_decoded (image : Image) : decodeAt image.linked 104 = some copyLoad := by
  cases image <;> decide +kernel
private theorem store_decoded (image : Image) : decodeAt image.linked 108 = some copyStore := by
  cases image <;> decide +kernel
private theorem decrease_decoded (image : Image) : decodeAt image.linked 112 = some copyDecrease := by
  cases image <;> decide +kernel
private theorem branch_decoded (image : Image) : decodeAt image.linked 116 = some copyBranch := by
  cases image <;> decide +kernel

private def blobObservation (pc sp : BitVec 64) (offset next : BitVec 64)
    (access : List DataAccess) : InstructionObservation :=
  ⟨pc + offset, pc + next, sp, sp, access⟩

def copyObservations (pc sp src dst : BitVec 64) (last : Bool) : List InstructionObservation :=
  [blobObservation pc sp 0 4 [⟨false, src, 8⟩, ⟨false, src + 8#64, 8⟩],
   blobObservation pc sp 4 8 [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩],
   blobObservation pc sp 8 12 [],
   blobObservation pc sp 12 (if last then 16 else 0) []]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem copy_block_fetched (image : Image) (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = base + 104#64)
    (loaded : (codeAt image.linked base).CodeLoaded s.mem)
    (live : s.status = .Running) (rights : CopyBlockGrants s) :
    ∃ trace, Replay (codeAt image.linked base) s copyBlobBlock trace (runDecoded copyBlobBlock s) ∧
      trace = copyObservations s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x10)
        (s.readReg64 .x12 == 1#64) := by
  let a := execute copyLoad s
  let b := execute copyStore a
  let c := execute copyDecrease b
  have load : a = blockLoad s := block_load s rights.readLow rights.readHigh
  have store : b = blockStore a := block_store a
    (by rw [load]; exact rights.writeLow) (by rw [load]; exact rights.writeHigh)
  have aPC : a.pc = base + 108#64 := by
    rw [load]
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have bPC : b.pc = base + 112#64 := by
    rw [store]
    change a.pc + 4#64 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.pc = base + 116#64 := by
    change b.pc + 4#64 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have aLive : a.status = .Running := by rw [load]; exact live
  have bLive : b.status = .Running := by rw [store]; exact aLive
  have cLive : c.status = .Running := bLive
  have finalLive := (copy_block_result s rights).live.trans live
  have first := fetch_site pc (by decide) (load_decoded image)
  have second := fetch_site aPC (by decide) (store_decoded image)
  have third := fetch_site bPC (by decide) (decrease_decoded image)
  have fourth := fetch_site cPC (by decide) (branch_decoded image)
  have aCode := permitted_codeLoaded copyLoad (by decide) s loaded
  have bCode := permitted_codeLoaded copyStore (by decide) a aCode
  have cCode := permitted_codeLoaded copyDecrease (by decide) b bCode
  refine ⟨[instructionObservation copyLoad s, instructionObservation copyStore a,
    instructionObservation copyDecrease b, instructionObservation copyBranch c], ?_, ?_⟩
  · exact .step live first (loaded_fetch_of_fetch loaded first)
      (.step aLive second (loaded_fetch_of_fetch aCode second)
        (.step bLive third (loaded_fetch_of_fetch bCode third)
          (.step cLive fourth (loaded_fetch_of_fetch cCode fourth) (.nil _ finalLive))))
  · have physA : a.pc = s.pc + 4#64 := load ▸ rfl
    have physB : b.pc = s.pc + 8#64 := by
      change b.pc = _
      rw [store]
      change a.pc + 4#64 = _
      rw [physA, BitVec.add_assoc]
      rfl
    have physC : c.pc = s.pc + 12#64 := by
      change b.pc + 4#64 = _
      rw [physB, BitVec.add_assoc]
      rfl
    have loadSP : a.sp = s.sp := load ▸ rfl
    have storeSP : b.sp = s.sp := store ▸ loadSP
    have subSP : c.sp = s.sp := storeSP
    have dst : a.readReg64 .x10 = s.readReg64 .x10 := load ▸ rfl
    have next : (execute copyBranch c).pc = s.pc + if s.readReg64 .x12 = 1#64 then 16 else 0 :=
      (copy_block_result s rights).pc
    have outSP : (execute copyBranch c).sp = s.sp := (copy_block_result s rights).stack
    change ([⟨s.pc, a.pc, s.sp, a.sp, dataAccesses copyLoad s⟩,
      ⟨a.pc, b.pc, a.sp, b.sp, dataAccesses copyStore a⟩,
      ⟨b.pc, c.pc, b.sp, c.sp, dataAccesses copyDecrease b⟩,
      ⟨c.pc, (execute copyBranch c).pc, c.sp, (execute copyBranch c).sp, dataAccesses copyBranch c⟩] : List InstructionObservation) = _
    have noAccess : dataAccesses copyBranch c = [] := rfl
    rw [noAccess, next, outSP]
    simp [copyObservations, blobObservation, copyLoad, copyStore, copyDecrease,
      dataAccesses, Arm64.evalAddrMode, physA, physB, physC, loadSP, storeSP, subSP, dst]

def copyInstructions : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => copyInstructions n ++ copyBlobBlock

theorem allowed_copy_instructions (n : Nat) : (copyInstructions n).all localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyInstructions, List.all_append, ih, Bool.true_and]
    decide +kernel

def blobObservations (pc sp src dst : BitVec 64) (blocks : Nat) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => blobObservations pc sp src dst blocks n ++
    copyObservations pc sp
      (src + BitVec.ofNat 64 (16 * n)) (dst + BitVec.ofNat 64 (16 * n))
      (n + 1 == blocks)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem copy_loop_fetched (image : Image) (base : BitVec 64) (s : Arm64.State)
    (blocks done : Nat) (positive : 0 < blocks) (bound : 16 * blocks < 2 ^ 64) (fits : done ≤ blocks)
    (count : s.readReg64 .x12 = BitVec.ofNat 64 blocks) (grants : BlobCopyGrants s blocks)
    (pc : s.pc = base + 104#64)
    (loaded : (codeAt image.linked base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ trace, Replay (codeAt image.linked base) s (copyInstructions done) trace (copyBlocks s done) ∧
      trace.length = 4 * done ∧
      trace = blobObservations s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x10) blocks done := by
  induction done with
  | zero => exact ⟨[], .nil _ live, rfl, rfl⟩
  | succ done ih =>
    have earlier : done ≤ blocks := by omega
    obtain ⟨start, prefixRun, prefixLen, prefixTrace⟩ := ih earlier
    let t := copyBlocks s done
    have prev := blob_copy_prefix s blocks done positive bound earlier count grants
    have currentPC : t.pc = base + 104#64 := by
      rw [prev.pc, if_neg (show done ≠ blocks by omega)]
      simpa using pc
    have currentCode := prefixRun.keeps_code (allowed_copy_instructions done) loaded
    have word0 : 16 * done = 8 * (2 * done) := by omega
    have word1 (p : BitVec 64) : p + BitVec.ofNat 64 (16 * done) + 8#64 =
        p + BitVec.ofNat 64 (8 * (2 * done + 1)) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = (8#64) from rfl, ← BitVec.ofNat_add]
      exact congrArg (fun n : Nat => p + BitVec.ofNat 64 n) (by omega)
    have ready : CopyBlockGrants t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [prev.source, word0, prev.memory]
        exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (grants.reads _ (by omega))
      · rw [prev.source, word1, prev.memory]
        exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (grants.reads _ (by omega))
      · rw [prev.dest, word0, prev.memory, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
        exact grants.writes _ (by omega)
      · rw [prev.dest, word1, prev.memory, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
        exact grants.writes _ (by omega)
    obtain ⟨tail, blockRun, blockLen⟩ := copy_block_fetched image base t currentPC currentCode
      (prev.live.trans live) ready
    have length : tail.length = 4 := by rw [blockLen]; rfl
    refine ⟨start ++ tail, prefixRun.append blockRun, by simp [prefixLen, length, Nat.mul_succ], ?_⟩
    rw [prefixTrace, blockLen]
    have before : t.pc = s.pc := currentPC.trans pc.symm
    have lengthReg := prev.count
    rw [before, prev.stack, prev.source, prev.dest, lengthReg]
    have last (left : Nat) (low : left < 2 ^ 64) :
        (BitVec.ofNat 64 left == 1#64) = (left == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro eq
        have nat := congrArg BitVec.toNat eq
        change (BitVec.ofNat 64 left).toNat = 1 at nat
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt low] at nat
      · intro eq
        rw [eq]
    have finish : (blocks - done == 1) = (done + 1 == blocks) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    rw [last _ (by omega), finish]
    rfl

end Crypto.Kzg.Challenge.ARM64
