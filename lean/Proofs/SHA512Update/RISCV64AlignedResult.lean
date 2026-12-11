import Proofs.SHA512Update.RISCV64FinishFilled
import Proofs.SHA512Update.RISCV64DirectResult

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.SHA512Blocks.RISCV64 (returned Subcall snapshot)
open Crypto.SHA512Blocks.RISCV64.Caller (skipBlocksCode skipBlocksImage skipBlocksChecked skipBlocksBound
  gateEffect tailReturned tailEnd)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven segmentFromLoadedText borrowedSegment_observed)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.SHA512Update.ARM64 (readInput StateMatches read_chain_word)
open Crypto.Reference.SHA512Update (ethLibChain updateByteList pending segmentBytes)
open Crypto.Reference.SHA512Blocks (sha512Blocks readState compressBlocks readBlocks)
open Crypto.ChaCha20 (readBytes)

def progressedGate (s : CPU) := execute skipBlocksCode (filledStage s)
def progressedCore (s : CPU) := directTarget (progressedGate s)
def alignedEnd (s : CPU) := if filledCount s = 0#64 then progressedGate s
  else returned (progressedCore s) (filledCount s).toNat

theorem filledResidual_word (s : CPU) :
    (filledStage s).reg 18#5 &&& 127#64 = BitVec.ofNat 64 (filledResidual s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat]
  change filledResidual s = filledResidual s % 2^64
  exact (Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 128)).trans
    (by decide : 128 < 2^64))).symm

private theorem lowThree_aligned {p : Addr} (h : p &&& 7#64 = 0#64) : p.toNat % 8 = 0 := by
  have eq := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7#64).toNat = 2^3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at eq
  exact eq

private theorem noCompression (state : Crypto.Reference.SHA512Block.State) :
    compressBlocks state [] = state := rfl

structure AlignedTiming (base : Addr) (s : CPU) (message : Crypto.Reference.ByteList) : Prop where
  gate : SegmentAccess skipBlocksImage skipBlocksCode (filledStage s) (progressedGate s)
  dispatch : filledCount s ≠ 0#64 → Nonempty (DirectPlacement (progressedGate s))
  tail : TailSite base s (alignedEnd s) message (refillCount s + filledBytes s) (filledResidual s)
  length : (alignedEnd s).reg 18#5 = (filledStage s).reg 18#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] returned filledStage described opened directTarget directPrepared segmentBytes compressBlocks in
theorem CallerMemory.aligned_result_with_admission {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (aligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 = 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    AlignedTiming base s message ∧ (
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let stage := alignedEnd s
    let out := tailReturned stage (filledResidual s)
    BorrowedPhase (updateScope base s extent).protected s out ∧
      ReturnResult s (tailEnd stage (filledResidual s)) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p)) := by
  let initial := filledStage s
  let phase := progressedGate s
  let core := progressedCore s
  let q := filledCount s
  let n := refillCount s
  let bytes := filledBytes s
  let residual := filledResidual s
  let ctx := s.reg 10#5
  let input := readInput s.mem ctx
  let front := c.filled_result active enough
  have entering : initial.pc = base + 138#64 := front.pc.trans (congrArg (base + ·) (if_pos aligned))
  obtain ⟨_, path⟩ := front.replay
  have text := c.updateCode.native path
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have split : update.take 48 ++ skipBlocksImage ++ update.drop 50 = update := by decide +kernel
  have gate : SegmentAccess skipBlocksImage skipBlocksCode initial phase :=
    segmentFromLoadedText base (update.take 48) skipBlocksImage (update.drop 50) skipBlocksCode
      entering (entering.symm ▸ forwardEven base 138 evenBase (by decide))
      (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have throughGate := borrowedSegment_observed gate skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound
    (c.permissions.preserved path.permissions)
  have prefixPath := path.append throughGate
  obtain ⟨number, length, context, source, stack, memory, pc⟩ := gateEffect initial
  have gateCtx : phase.reg 8#5 = ctx := context.trans front.context
  have gateSP : phase.reg 2#5 = s.reg 2#5 - 112#64 := stack.trans front.frame
  have src : phase.reg 9#5 = s.reg 11#5 + BitVec.ofNat 64 (message.offset + n) := source.trans front.source
  have remain : phase.reg 18#5 = initial.reg 18#5 := length
  have numbered : phase.reg 12#5 = q := number
  have mem : phase.mem = initial.mem := memory
  have cursor : phase.pc = base + (if q = 0#64 then 162#64 else 144#64) := by
    change phase.pc = initial.pc + (if q = 0#64 then 24#64 else 6#64) at pc
    rw [pc, entering, BitVec.add_assoc]
    split <;> rfl
  have part : n + bytes + residual = message.bytes.size := c.filled_partition active enough
  have small : residual < 128 := Nat.mod_lt _ (by decide)
  have reference := (c.filled_reference active enough).2.2
  by_cases empty : q = 0#64
  · change filledCount s = 0#64 at empty
    simp only [alignedEnd, if_pos empty]
    have stable : FilledPreserves s phase := by
      intro p a b cc d
      rw [mem]
      exact c.filled_preserves active enough p a b cc d
    have bytesZero : bytes = 0 := by simp [bytes, filledBytes, empty]
    have site : TailSite base s phase message (n + bytes) residual := by
      refine ⟨cursor.trans (congrArg (base + ·) (if_pos empty)), gateCtx, gateSP, ?_, ?_, part.le,
        small, c.filled_saved gateSP stable⟩
      · rw [bytesZero, Nat.add_zero]
        exact src
      · rw [remain]
        exact filledResidual_word s
    refine ⟨⟨gate, (fun h => (h empty).elim), (by simpa only [alignedEnd, if_pos empty] using site), (by simpa only [alignedEnd, if_pos empty] using remain)⟩, ?_⟩
    apply c.finish_filled site ⟨_, prefixPath⟩ stable active enough fit
    change (readInput phase.mem ctx).chain = compressBlocks
      (compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1))
      (readBlocks (segmentBytes message.bytes.data n bytes).toArray q.toNat)
    rw [mem, reference]
    have zero : q.toNat = 0 := congrArg BitVec.toNat empty
    have blocksZero : readBlocks (segmentBytes message.bytes.data n bytes).toArray q.toNat = [] := by
      rw [zero]
      rfl
    rw [blocksZero, noCompression]
  · change filledCount s ≠ 0#64 at empty
    simp only [alignedEnd, if_neg empty]
    let stage := returned core q.toNat
    have site : DirectSite base s phase message n := by
      refine ⟨cursor.trans (congrArg (base + ·) (if_neg empty)), gateSP, gateCtx, src, ?_, ?_, ?_⟩
      · rw [src]
        exact lowThree_aligned aligned
      · intro h
        exact empty (numbered.symm.trans h)
      · rw [numbered]
        change n + bytes ≤ _
        omega
    have dispatch := c.direct_admission site prefixPath
    obtain ⟨ev, run, _, _⟩ := direct_compression_matched dispatch dispatch
      (c.permissions.preserved prefixPath.permissions) (c.permissions.preserved prefixPath.permissions)
      ⟨rfl, fun _ _ => rfl⟩
    have suffix := (congrArg (fun count : Addr =>
      Crypto.Ed25519.PublicKey.RISCV64.BorrowedSailTrace (updateScope base s extent).protected phase ev
        (returned core count.toNat)) numbered).mp run
    have abi := ((congrArg (Subcall core) numbered).mp dispatch.core).abi
    have e := direct_entry site.pc
    have controls : (directPrepared phase).reg 8#5 = phase.reg 8#5 ∧
        (directPrepared phase).reg 18#5 = phase.reg 18#5 ∧
        (directPrepared phase).reg 9#5 = phase.reg 9#5 + (phase.reg 12#5 <<< 7) := by
      simpa only [directPrepared] using direct_buffers_keep phase
    have coreControls : core.reg 8#5 = (directPrepared phase).reg 8#5 ∧
        core.reg 18#5 = (directPrepared phase).reg 18#5 ∧ core.reg 9#5 = (directPrepared phase).reg 9#5 := by
      simpa only [core, progressedCore, phase, directTarget] using direct_call_keep (directPrepared phase)
    have stageSP : stage.reg 2#5 = s.reg 2#5 - 112#64 := abi.stack.trans (e.stack.trans gateSP)
    have stageCtx : stage.reg 8#5 = ctx := (abi.saved 1).trans (coreControls.1.trans (controls.1.trans gateCtx))
    have stageSource : stage.reg 9#5 =
        s.reg 11#5 + BitVec.ofNat 64 (message.offset + (n + bytes)) := by
      have h := (abi.saved 2).trans (coreControls.2.2.trans controls.2.2)
      rw [src, numbered, filledBytes_val s, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] at h
      exact h
    have stageLength : stage.reg 18#5 = initial.reg 18#5 :=
      (abi.saved 3).trans (coreControls.2.1.trans (controls.2.1.trans remain))
    have keep : FilledPreserves s stage := by
      intro p a b cc d
      have preserve := c.direct_preserves site dispatch p a b cc
      change (returned core (phase.reg 12#5).toNat).mem.cells p = _ at preserve
      rw [numbered, mem] at preserve
      exact preserve.trans (c.filled_preserves active enough p a b cc d)
    have tail : TailSite base s stage message (n + bytes) residual := by
      refine ⟨abi.pc.trans e.ret, stageCtx, stageSP, stageSource, ?_, part.le, small,
        c.filled_saved stageSP keep⟩
      rw [stageLength]
      exact filledResidual_word s
    refine ⟨⟨gate, (fun _ => ⟨dispatch⟩), (by simpa only [alignedEnd, if_neg empty] using tail), (by simpa only [alignedEnd, if_neg empty] using stageLength)⟩, ?_⟩
    apply c.finish_filled tail ⟨_, prefixPath.append suffix⟩ keep active enough fit
    have stateCapture : (snapshot core q).state = readBytes initial.mem ctx 64 := by
      change readBytes core.mem (core.reg 10#5) 64 = _
      have coreCtx : core.reg 10#5 = ctx := e.context.trans gateCtx
      rw [coreCtx]
      apply Vector.ext
      intro i hi
      apply UInt8.toBitVec_inj.mp
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
      let p := ctx + BitVec.ofNat 64 i
      have inCtx : (contextRegion s).Contains p := caller_region_contains_offset _ c.context_valid _
        (by change i < 200; omega)
      apply read8_of_cell p
      exact (c.dispatch_preserves site p (fun h => c.contextStack p ⟨inCtx,
        regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h⟩)).trans
        (congrArg (fun m : Arm64.Memory => m.cells p) mem)
    have dataCapture : (snapshot core q).data = segmentBytes message.bytes.data n bytes := by
      change readBytes core.mem (core.reg 11#5) (128 * q.toNat) = _
      have coreSrc : core.reg 11#5 = _ := e.data.trans src
      rw [coreSrc]
      apply Vector.ext
      intro i hi
      apply UInt8.toBitVec_inj.mp
      have bound : n + i < message.bytes.size := by change i < bytes at hi; omega
      let p := s.reg 11#5 + BitVec.ofNat 64 (message.offset + (n + i))
      have inDesc : (descriptorRegion s extent).Contains p := by
        apply caller_region_contains_offset _ c.descriptor_valid
        change message.offset + (n + i) < extent
        have a := c.layout.2.2.1
        have b := c.layout.2.2.2
        have f := c.fits
        omega
      have noCtx : ¬ (contextRegion s).Contains p := fun h => c.contextDescriptor p ⟨h, inDesc⟩
      have noStack : ¬ (stackRegion s).Contains p := fun h => c.stackDescriptor p ⟨h, inDesc⟩
      have source : core.mem.cells p = s.mem.cells p :=
        (c.dispatch_preserves site p (fun h => noStack (regionSlice_inside _ _ _ c.stack_valid
          (by change 864 ≤ 864; decide) p h))).trans ((congrArg (fun m : Arm64.Memory => m.cells p) mem).trans
          ((front.stable p
            (fun h => noStack (regionSlice_inside _ _ _ c.stack_valid (by change 752 ≤ 864; decide) p h))
            (fun h => noStack (regionSlice_inside _ _ _ c.stack_valid (by change 864 ≤ 864; decide) p h))
            (fun h => noCtx (regionSlice_inside _ _ _ c.context_valid (by change 64 ≤ 200; decide) p h))
            (fun h => noCtx (regionSlice_inside _ _ _ c.context_valid
              (by change _ ≤ 200; have := front.total; omega) p h))).trans
            (described_cells c.opening p (c.save_gap p noStack) (c.count_gap p noCtx))))
      have seg : (segmentBytes message.bytes.data n bytes)[i] = message.bytes.data[n + i]! := by
        simp only [segmentBytes, Vector.getElem_ofFn]
      refine Eq.trans ?_ (congrArg UInt8.toBitVec seg).symm
      simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      rw [read8_of_cell p source]
      have h := c.encoded.bytes ⟨n + i, bound⟩
      change _ = message.bytes[n + i]!.toBitVec at h
      rw [getElem!_pos message.bytes (n + i) bound] at h
      rw [getElem!_pos message.bytes.data (n + i) bound]
      exact h
    have digest : (readInput stage.mem ctx).chain =
        (sha512Blocks (readState (snapshot core q).state) (snapshot core q).data.toArray q.toNat).2 := by
      apply Crypto.Reference.SHA512Digest.stateWords_injective
      apply Vector.ext
      intro i hi
      let w : Fin 8 := ⟨i, hi⟩
      change (readInput stage.mem ctx).chain.words.get w = _
      rw [read_chain_word]
      have same : core.reg 10#5 = ctx := e.context.trans gateCtx
      change stage.mem.read64 (ctx + Crypto.SHA512Block.RISCV64.wordOffset w.val) = _
      rw [← same]
      exact (((congrArg (Subcall core) numbered).mp dispatch.core).reference w).2
    rw [digest, stateCapture, dataCapture]
    change compressBlocks (readInput initial.mem ctx).chain _ = _
    rw [reference]

theorem CallerMemory.aligned_result {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (aligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 = 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let stage := alignedEnd s
    let out := tailReturned stage (filledResidual s)
    BorrowedPhase (updateScope base s extent).protected s out ∧
      ReturnResult s (tailEnd stage (filledResidual s)) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) :=
  (c.aligned_result_with_admission active enough aligned fit).2

end Crypto.SHA512Update.RISCV64
