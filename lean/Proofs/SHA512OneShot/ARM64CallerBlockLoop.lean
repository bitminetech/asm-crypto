import Proofs.SHA512OneShot.ARM64CallerBlockOperand
import Proofs.SHA512OneShot.BlockSuffix

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word Block)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.ARM64 (compressorDigest compressorTraceCode compressorDigest_control hashAddress blockProgram)
open Crypto.ARM64.Imported (runDecoded read8_of_cell caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

private theorem canKeepBlock : (blockSetup ++ compressorTraceCode ++ blockLatch).all linkedInstruction = true := by
  decide +kernel

private theorem carryMemory {base : Word} {call : Invocation base} {s t : Arm64.State} {e}
    (path : LinkedReplay s e t) (ready : CompressorMemory call s.mem)
    (image : (blockProgram (base + 624#64)).CodeLoaded t.mem) : CompressorMemory call t.mem := by
  have borrow (p : Word) (held : call.memory.scope.shared p) : t.mem.cells p = s.mem.cells p := by
    apply path.frame_outside_exclusive ready.permissions p
    rintro (digest | frame)
    · rcases held with input | image
      · exact call.caller.memory.digestInput p ⟨digest, input⟩
      · exact call.caller.memory.digestImage p ⟨digest, image⟩
    · rcases held with input | image
      · exact call.caller.memory.frameInput p ⟨frame, input⟩
      · exact call.caller.memory.frameImage p ⟨frame, image⟩
  refine ⟨fun off fit => path.keepsReadable _ _ (ready.frameRead off fit),
    fun off fit => path.keepsWritable _ _ (ready.frameWrite off fit),
    fun off fit => path.keepsReadable _ _ (ready.payloadRead off fit),
    fun i => path.keepsReadable _ _ (ready.tableRead i), ?_,
    ready.permissions.transport path.keepsPermissions, image, ?_⟩
  · intro i
    rw [← ready.constants i]
    apply read64_eq_of_cells
    intro j
    apply borrow
    right
    rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 1552 = 1552#64 from rfl, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.caller.memory.imageValid _
      (by change 1552 + (8 * i.val + j.val) < 2256; have := i.isLt; have := j.isLt; omega)
  · intro i hi
    have inside := caller_region_contains_offset _ call.caller.memory.payload_valid i hi
    rw [read8_of_cell _ (borrow _ (.inl (call.caller.memory.payload_inside inside)))]
    exact ready.payloadBytes i hi

private theorem nonzeroCount (n : Nat) (positive : 0 < n) (fits : n < 2^64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h
  have value := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at value
  change n = 0 at value
  omega

set_option maxRecDepth 8192 in
private theorem nextSite {base : Word} {call : Invocation base} {s : Arm64.State}
    {i : Fin (messageBlocks call.message.bytes.data).length} (site : BlockSiteAt call i s)
    (live : s.status = .Running) (n : Nat) (count : s.readReg64 .x2 = BitVec.ofNat 64 n + 1#64) :
    (runBlock s).status = .Running ∧ (runBlock s).readReg64 .x2 = BitVec.ofNat 64 n ∧
      ∀ h : i.val + 1 < (messageBlocks call.message.bytes.data).length, ∀ positive : 0 < n,
        n < 2^64 → BlockSiteAt call ⟨i.val + 1, h⟩ (runBlock s) := by
  let block := (messageBlocks call.message.bytes.data).get i
  let prep := runDecoded blockSetup s
  have ready := blockOperandFromSite site
  have start : s.pc = base + 624#64 + 8#64 := by rw [BitVec.add_assoc]; exact site.pc
  obtain ⟨_, native, _, _, pos, code, _⟩ := runBlock_tracePublic block block ready ready start start site.memory.text
    site.memory.text live live ⟨rfl, rfl, rfl, rfl⟩ (BitVec.ofNat 64 n) count count
  have path := LinkedReplay.from native canKeepBlock
  have prepSP : prep.sp = s.sp := rfl
  have prepHash : hashAddress prep = hashAddress s := by rw [show prep = _ from blockSetup_effect s]; rfl
  have prepSource : prep.readReg64 .x1 = s.readReg64 .x1 := by rw [show prep = _ from blockSetup_effect s]; rfl
  have prepCount : prep.readReg64 .x2 = s.readReg64 .x2 := by rw [show prep = _ from blockSetup_effect s]; rfl
  have body := compressorDigest_control prep ready.compressor
  have latch := blockLatch_effect (compressorDigest prep) (BitVec.ofNat 64 n) (body.blocks.trans (prepCount.trans count))
  refine ⟨native.done_running, latch.count, ?_⟩
  intro h positive fits
  have nz := nonzeroCount n positive fits
  have keeps := decoded_register_frame (fun r => r == 1) blockLatch (compressorDigest prep) (by decide +kernel)
  refine ⟨?_, latch.stack.trans (body.stack.trans (prepSP.trans site.stack)),
    latch.hash.trans (body.context.trans (prepHash.trans site.hash)), ?_, carryMemory path site.memory code⟩
  · rw [show (runBlock s).pc = _ from pos, if_neg nz, BitVec.add_assoc]
    rfl
  · have saved : (runBlock s).readReg64 .x1 = (compressorDigest prep).readReg64 .x1 :=
      keeps.regs 1 (by decide)
    rw [saved, body_advances_input prep ready.compressor, prepSource, site.source, BitVec.add_assoc,
      ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
    simp [Nat.mul_add]

set_option maxRecDepth 8192 in
private theorem suffixInputs {base : Word} (call : Invocation base) (n k : Nat)
    (size : k + n = (messageBlocks call.message.bytes.data).length) (t : Arm64.State) (live : t.status = .Running)
    (site : ∀ hk : k < (messageBlocks call.message.bytes.data).length, BlockSiteAt call ⟨k, hk⟩ t)
    (count : t.readReg64 .x2 = BitVec.ofNat 64 n) :
    LoopInputs ((messageBlocks call.message.bytes.data).drop k) t := by
  induction n generalizing k t with
  | zero =>
    have atEnd : k = (messageBlocks call.message.bytes.data).length := by omega
    rw [atEnd, List.drop_length]
    exact True.intro
  | succ n ih =>
    let blocks := messageBlocks call.message.bytes.data
    have index : k < blocks.length := by change k + (n + 1) = blocks.length at size; omega
    let i : Fin blocks.length := ⟨k, index⟩
    have ready := blockOperandFromSite (site index)
    have fits : blocks.length < 2^64 := by
      unfold blocks
      rw [messageBlocks_length]
      have h := call.caller.memory.countFits
      change call.message.bytes.size / 128 < 2^64
      omega
    have sizeNext : k + 1 + n = blocks.length := by
      change k + (n + 1) = blocks.length at size
      omega
    have count' : t.readReg64 .x2 = BitVec.ofNat 64 n + 1#64 := by
      simpa only [Nat.succ_eq_add_one, BitVec.ofNat_add] using count
    have after := nextSite (site index) live n count'
    change LoopInputs (blocks.drop i.val) t
    rw [drop_block_cons blocks i]
    exact ⟨ready, ih (k + 1) sizeNext _ after.1
      (fun more => after.2.2 more (by change k + 1 < blocks.length at more; omega) (by omega)) after.2.1⟩

set_option maxRecDepth 8192 in
theorem callerBlockLoop {base : Word} (call : Invocation base) (nonempty : messageBlocks call.message.bytes.data ≠ []) :
    LoopInputs (messageBlocks call.message.bytes.data) call.firstBlock := by
  let blocks := messageBlocks call.message.bytes.data
  have site := callerCompressorSite call nonempty
  have ready : ∀ h : 0 < blocks.length, BlockSiteAt call ⟨0, h⟩ call.firstBlock := by
    intro h
    refine ⟨site.pc, site.stack, ?_, ?_, ?_⟩
    · rw [site.hash]
      change call.view.sp - 304#64 = call.view.sp - 1040#64 + 736#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    · change call.firstBlock.readReg64 .x1 = call.view.readReg64 .x0 + BitVec.ofNat 64 call.message.offset + 0#64
      rw [BitVec.add_zero]
      exact site.source
    · rw [site.memory]
      exact callerCompressorMemory call
  exact suffixInputs call blocks.length 0 (Nat.zero_add _) _ site.live ready site.count

end Crypto.SHA512OneShot.ARM64
