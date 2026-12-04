import Proofs.X25519.ARM64FinalLoad
import Proofs.X25519.ARM64InverseFrame
import Proofs.X25519.ARM64ReductionFrame

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.X25519.Add (FieldElement modulus ofLE_words)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)
open Crypto.Ed25519.Freeze (reduceWords_value)
open EthLib.Base.ByteOrder (ofLE)

theorem LoopRun.decoded_refines {base : BitVec 64} {s out : Arm64.State}
    {scalar u : FieldElement} {last : Bool}
    (initial : Initialized u (fieldImage s.mem s.sp))
    (run : LoopRun base (decodeScalar scalar) 254 false s last out) :
    project (fieldImage out.mem out.sp).residues last =
      ladderRemaining (decodeScalar scalar) (decodeU u % modulus) 255
        (LadderState.initial (decodeU u % modulus)) := by
  have stepped := run.refines
  rwa [initial.coordinate, initial.points] at stepped

theorem load_replay_bytes : checkStraightLine image 548 loadResult = true := by decide +kernel

theorem reduce_replay_bytes : checkStraightLine image 556 reduction = true := by decide +kernel

structure AffineRun (base : BitVec 64) (s out : Arm64.State) : Prop where
  path : ∃ afterInverse afterProduct,
    InvokedInverse base s afterInverse ∧
    InvokedWork base finalMulSite (.mul .temp .x2 .temp) afterInverse afterProduct ∧
    out = runDecoded reduction (runDecoded loadResult afterProduct) ∧
    ∃ loadTrace reductionTrace, Replay (image base) afterProduct loadResult loadTrace (runDecoded loadResult afterProduct) ∧
    Replay (image base) (runDecoded loadResult afterProduct) reduction reductionTrace out
  loaded : (image base).CodeLoaded out.mem
  stack : out.sp = s.sp
  pc : out.pc = base + 660#64
  destination : out.readReg64 .x20 = s.readReg64 .x20
  live : out.status = .Running
  cellsOutside : ∀ p : BitVec 64,
    ¬ (stackRegion s.sp 224).Contains p → ¬ (slotRegion s.sp .temp).Contains p →
    32 ≤ (p - (s.sp + BitVec.ofNat 64 Slot.temp.offset)).toNat →
    64 ≤ (p - (s.sp - 64#64)).toNat → out.mem.cells p = s.mem.cells p
  correct : ∀ {scalar u : FieldElement} {preSwap : FieldImage} {last : Bool},
    fieldImage s.mem s.sp = preSwap.swap last →
    project preSwap.residues last = ladderRemaining (decodeScalar scalar) (decodeU u % modulus) 255
      (LadderState.initial (decodeU u % modulus)) →
    ofLE (outputWords out).bytes = sharedCoordinate scalar u

theorem run_affine {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base + 520#64) (ready : WorkReady base s)
    (loaded : InverseInputs base s) (entry : Invert.ARM64.EntryRegions (swapPrepared invertSite s))
    (full : (⟨s.sp, 512⟩ : Crypto.Baseline.Region).Valid) :
    ∃ out, AffineRun base s out := by
  have room := entry.available
  rw [swapPrepared_stack] at room
  obtain ⟨afterInverse, inv⟩ := invoke_inverse pc ready loaded entry
  have afterReady := inv.ready ready
  obtain ⟨afterProduct, mul, inverse, product⟩ := final_multiply inv afterReady full room
  have productReady := mul.ready afterReady
  have read : blockRead afterProduct.mem (afterProduct.sp + BitVec.ofNat 64 Slot.temp.offset) := by
    intro i
    exact productReady.slots.reads .temp i
  let loadedResult := runDecoded loadResult afterProduct
  let reduced := runDecoded reduction loadedResult
  obtain ⟨result, loadMem, loadStack, loadPC, loadStatus, loadDest⟩ :=
    result_load_effect afterProduct productReady.aligned read
  obtain ⟨reduceMem, reduceStack, reduceStatus, reducePC⟩ := reduction_state loadedResult
  obtain ⟨_, _, _, _, _, effect, _⟩ := mul.lowered
  have mulPC : afterProduct.pc = base + 548#64 := mul.returned.trans (BitVec.add_assoc _ _ _)
  have loadedLive : loadedResult.status = .Running := loadStatus.trans mul.running
  have reducedLive : reduced.status = .Running := reduceStatus.trans loadedLive
  have loadedPC : loadedResult.pc = base + BitVec.ofNat 64 556 := by
    unfold loadedResult
    rw [loadPC, mulPC, BitVec.add_assoc]
    rfl
  obtain ⟨_, loadPath⟩ := fragment_replay load_replay_bytes mulPC productReady.top loadedLive
  have loadedCode := replay_keeps_other_image loadPath (checkStraightLine_permitted load_replay_bytes)
    productReady.top
  obtain ⟨_, reducePath⟩ := fragment_replay reduce_replay_bytes loadedPC loadedCode reducedLive
  have reducedCode := replay_keeps_other_image reducePath (checkStraightLine_permitted reduce_replay_bytes)
    loadedCode
  have atOutput : reduced.pc = base + 660#64 := by
    unfold reduced
    rw [reducePC]
    unfold loadedResult
    rw [loadPC, mulPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  refine ⟨reduced, ⟨⟨afterInverse, afterProduct, inv, mul, rfl, _, _, loadPath, reducePath⟩,
    reducedCode, reduceStack.trans (loadStack.trans (effect.sp.trans inv.sp)), atOutput,
    (reduction_destination loadedResult).trans (loadDest.trans ((mul.keeps_reg 20 (by decide) (by decide)).trans inv.destination)),
    reduceStatus.trans (loadStatus.trans mul.running), ?_, ?_⟩⟩
  · intro p noDeep noSlot apartSlot apartScratch
    have noWrites := effect.cells p
    change 32 ≤ (p - (afterInverse.sp + BitVec.ofNat 64 Slot.temp.offset)).toNat →
      64 ≤ (p - (afterInverse.sp - 64#64)).toNat → _ at noWrites
    rw [inv.sp] at noWrites
    unfold reduced
    rw [reduceMem]
    unfold loadedResult
    rw [loadMem]
    exact (noWrites apartSlot apartScratch).trans (inv.cells p noDeep noSlot)
  · intro scalar u preSwap last swapped points
    rw [swapped] at inverse product
    have coordinate := affine_result_of_projection points inverse product
    unfold reduced loadedResult
    rw [reduction_effect, result, ofLE_words, reduceWords_value]
    simpa only [fieldImage, ofLE_words] using coordinate

end Crypto.X25519.Ladder.ARM64
