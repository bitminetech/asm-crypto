import Proofs.SHA512Blocks.ARM64OrdinaryUpdate
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference (sha512InitialWord)
open Crypto.Reference.SHA512Block (Word initial)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset)
open Crypto.SHA512Block.ARM64 (wrapperUpdateArgs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)

private theorem entryIV {base : Word} (call : Invocation base) (i : Fin 8) :
    Crypto.SHA512.ARM64.readIV (initEntry call.view) i.val = sha512InitialWord i := by
  let s := call.view
  let init := initEntry s
  have stage := initStages call
  have pool : Crypto.SHA512.ARM64.pool init = base + 2280#64 := by
    unfold Crypto.SHA512.ARM64.pool
    rw [show init.pc = _ from stage.pc, BitVec.add_assoc]
    rfl
  unfold Crypto.SHA512.ARM64.readIV
  rw [show Crypto.SHA512.ARM64.pool (initEntry s) = _ from pool, ← call.caller.image.initial i,
    ← show s.mem.read64 (base + 2280#64 + BitVec.ofNat 64 (8 * i.val)) =
      call.state.mem.read64 (base + 2280#64 + BitVec.ofNat 64 (8 * i.val)) from
      call.read64 _]
  apply read64_eq_of_cells
  obtain ⟨_, trace⟩ := stage.path
  intro j
  apply trace.frame_outside_exclusive call.scoped
  rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 2280 = 2280#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  let p := base + BitVec.ofNat 64 (2280 + (8 * i.val + j.val))
  have inside : call.memory.image.Contains p := caller_region_contains_offset _ call.caller.memory.imageValid _
    (by change 2280 + (8 * i.val + j.val) < 2352; have := i.isLt; have := j.isLt; omega)
  intro exclusive
  rcases exclusive with digest | stack
  · exact call.caller.memory.digestImage p ⟨digest, inside⟩
  · exact call.caller.memory.frameImage p ⟨stack, inside⟩

set_option maxRecDepth 8192 in
theorem ordinaryUpdateDigest {base : Word} (call : Invocation base) (i : Fin 8) :
    (updateEntry call.view).mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.words.get i := by
  let s := call.view
  let init := initEntry s
  have stage := initStages call
  have memory (t : Arm64.State) : (runDecoded [updateBranch] (runDecoded wrapperUpdateArgs t)).mem = t.mem := rfl
  have words := (Crypto.SHA512.ARM64.arm_effect init stage.operands).1
  have buf : init.readReg64 .x0 = s.sp - 304#64 := (initContext s).trans (initStack s stage.frame)
  rw [show (updateEntry s).mem = _ from memory (initialized s), show (initialized s).mem = _ from words,
    Crypto.SHA512.ARM64.buffer, buf]
  have stored := writeWords_word init.mem (s.sp - 304#64) (Crypto.SHA512.ARM64.outputWord init) 9 i.val
    (by have := i.isLt; omega) (by decide)
  rw [stored, Crypto.SHA512.ARM64.outputWord, if_pos i.isLt]
  exact (entryIV call i).trans ((show ∀ j : Fin 8, sha512InitialWord j = initial.words.get j by
    intro j
    fin_cases j <;> rfl) i)

end Crypto.SHA512Blocks.ARM64.Caller
