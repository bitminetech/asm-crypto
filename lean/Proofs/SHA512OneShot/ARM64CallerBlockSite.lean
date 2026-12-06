import Proofs.SHA512OneShot.ARM64CallerUpdateFront
import Proofs.SHA512OneShot.ARM64UpdateBlocks
import Reference.SHA512Digest

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference (ByteList sha512InitialWord)
open Crypto.Reference.SHA512Block (Word initial)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.SHA512Block.ARM64 (wrapperInitEntry wrapperInitialized wrapperUpdateEntry wrapperCallee wrapperUpdateArgs
  updateSaved updateFrontDone initContext seedFrame_keepsWordAbove SeedRoutine seedFrame_enter)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.Keccak256 (logical_perm logicalPermission logical_read64)

private theorem entryIV {base : Word} (call : Invocation base) (i : Fin 8) :
    Crypto.SHA512.ARM64.readIV (wrapperInitEntry call.view) i.val = sha512InitialWord i := by
  let s := call.view
  let init := wrapperInitEntry s
  have stage := callerInitStages call
  have pool : Crypto.SHA512.ARM64.pool init = base + 2192#64 := by
    unfold Crypto.SHA512.ARM64.pool
    rw [show init.pc = _ from stage.pc, BitVec.add_assoc]
    rfl
  unfold Crypto.SHA512.ARM64.readIV
  rw [pool, ← call.caller.image.initial i, ← show s.mem.read64 (base + 2192#64 + BitVec.ofNat 64 (8 * i.val)) =
      call.state.mem.read64 (base + 2192#64 + BitVec.ofNat 64 (8 * i.val)) from
      logical_read64 call.memory call.message call.state.mem _]
  apply read64_eq_of_cells
  obtain ⟨_, trace⟩ := stage.path
  intro j
  apply trace.keeps_rx_cell
  rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 2192 = 2192#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  let p := base + BitVec.ofNat 64 (2192 + (8 * i.val + j.val))
  have inside : call.memory.image.Contains p := caller_region_contains_offset _ call.caller.memory.imageValid _
    (by change 2192 + (8 * i.val + j.val) < 2256; have := i.isLt; have := j.isLt; omega)
  change s.mem.perm p = _
  rw [show s.mem.perm p = _ from logical_perm call.memory call.message call.state.mem p,
    logicalPermission, if_pos inside]

private theorem initializedWord {base : Word} (call : Invocation base) (i : Fin 8) :
    (wrapperUpdateEntry call.view).mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.words.get i := by
  let s := call.view
  let init := wrapperInitEntry s
  have stage := callerInitStages call
  have memory (t : Arm64.State) : (wrapperCallee .update (runDecoded wrapperUpdateArgs t)).mem = t.mem := rfl
  have words := (Crypto.SHA512.ARM64.arm_effect init stage.operands).1
  have h : init.readReg64 .x0 = s.sp - 304#64 := (initContext s).trans stage.stack
  rw [show (wrapperUpdateEntry s).mem = _ from memory (wrapperInitialized s), show (wrapperInitialized s).mem = _ from words,
    Crypto.SHA512.ARM64.buffer, h]
  have stored := writeWords_word init.mem (s.sp - 304#64) (Crypto.SHA512.ARM64.outputWord init) 9 i.val
    (by have := i.isLt; omega) (by decide)
  rw [stored, Crypto.SHA512.ARM64.outputWord, if_pos i.isLt]
  exact (entryIV call i).trans (by
    have h : ∀ k : Fin 8, sha512InitialWord k = initial.words.get k := by
      intro k
      fin_cases k <;> rfl
    exact h i)

structure CallerBlockSite (base : Word) (s : Arm64.State) (m : ByteList) : Prop where
  cursor : (updateFrontDone (wrapperUpdateEntry s)).pc = base + 300#64
  stack : (updateFrontDone (wrapperUpdateEntry s)).sp = s.sp - 400#64
  context : (updateFrontDone (wrapperUpdateEntry s)).readReg64 .x19 = s.sp - 304#64
  source : (updateFrontDone (wrapperUpdateEntry s)).readReg64 .x20 = s.readReg64 .x0 + BitVec.ofNat 64 m.offset
  length : (updateFrontDone (wrapperUpdateEntry s)).readReg64 .x21 = BitVec.ofNat 64 m.bytes.size
  live : (updateFrontDone (wrapperUpdateEntry s)).status = .Running
  digest : updateHash (updateFrontDone (wrapperUpdateEntry s)) = initial

private theorem updateHash_at (s : Arm64.State) (i : Fin 8) :
    (updateHash s).words.get i = s.mem.read64 (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

private theorem contextBeforeCount (p : Word) (i j : Fin 8) :
    8 ≤ (p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (p + 64#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm p, BitVec.add_sub_cancel]
  exact (show ∀ i j : Fin 8, 8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 64#64).toNat
    by decide +kernel) i j

set_option maxRecDepth 8192 in
theorem callerBlockSite {base : Word} (call : Invocation base) : CallerBlockSite base call.view call.message := by
  let s := call.view
  let up := wrapperUpdateEntry s
  let saved := updateSaved up
  let front := updateFrontDone up
  have stage := callerUpdateStage call
  have ready := callerUpdateFront call
  have frame := seedFrame_enter .update up ready.frame
  have native := updateFront_effect saved _ ready.ready
  have offset := ready.encoded.offset
  have src : front.readReg64 .x20 = s.readReg64 .x0 + BitVec.ofNat 64 call.message.offset := by
    rw [show front.readReg64 .x20 = _ from native.source, ready.descriptor, offset]
  have context : front.readReg64 .x19 = s.sp - 304#64 := native.context.trans ready.context
  have savePC : saved.pc = up.pc + 28#64 := by
    have h := Crypto.HMACSHA256.ARM64.enter_code up 96#64 ready.frame.aligned ready.frame.bottom ready.frame.write
    change (runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96#64) up).pc = _
    rw [h]
    rfl
  refine ⟨?_, ?_, context, src, native.count, native.status.trans (frame.status.trans stage.running), ?_⟩
  · rw [show front.pc = _ from native.pc, savePC, stage.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [show front.sp = _ from native.stack, show saved.sp = _ from frame.stack, stage.stack,
      SeedRoutine.locals, BitVec.sub_zero, BitVec.sub_sub]
    rfl
  · apply stateWords_injective
    apply Vector.ext
    intro k h
    let i : Fin 8 := ⟨k, h⟩
    change (updateHash front).words.get i = initial.words.get i
    rw [updateHash_at, context, show front.mem = _ from native.memory, ready.context]
    have cells : (saved.mem.write64 (s.sp - 304#64 + 64#64) (BitVec.ofNat 64 call.message.bytes.size)).read64
        (s.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
        saved.mem.read64 (s.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      exact write64_cells_outside _ _ _ _ (contextBeforeCount _ i j)
    rw [cells, ← stage.stack]
    have kept := seedFrame_keepsWordAbove .update up ready.frame (8 * i.val) (by have := i.isLt; omega)
    exact kept.trans (by rw [stage.stack]; exact initializedWord call i)

end Crypto.SHA512OneShot.ARM64
