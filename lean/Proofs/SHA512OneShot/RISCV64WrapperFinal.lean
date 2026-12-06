import Proofs.SHA512OneShot.RISCV64WrapperInit
import Proofs.SHA512OneShot.RISCV64UpdateReference
import Proofs.SHA512OneShot.RISCV64FinalizeABI

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute caller_enter_execution savedBase)
open Crypto.SHA512Block.RISCV64 (SeedInitInput seedWrapperInitEntry seedWrapperUpdateEntry seedWrapperUpdate_pc
  seedUpdateEntered seedFinalizeEntered seedFinalizeEntered_register seedWrapperFinal seedWrapperFinal_effect
  seedWrapperContext wrapperUpdateEntry_view seedBuffer enter_stack
  seedWrapperInit_effect seedWrapperEntered wordOffset contextCount contextBuffer)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (State compress initial)
open Crypto.Reference.SHA512Digest (messageBlocks remainder remainder_size stateWords_injective)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (read8_of_cell)

def wrapperUpdateOut (s : CPU) (message : ByteList) := messageUpdate (seedWrapperUpdateEntry s) message
def wrapperFinalEntry (s : CPU) (message : ByteList) := execute seedWrapperFinal (wrapperUpdateOut s message)

structure WrapperFinalData (s out : CPU) (message : ByteList) : Prop where
  ctx : out.reg 10#5 = seedWrapperContext s
  dst : out.reg 11#5 = s.reg 11#5
  length : out.mem.read64 (out.reg 10#5 + 64#64) = BitVec.ofNat 64 message.bytes.size
  tail : MessageBytes out.mem (seedBuffer out) (remainder message.bytes.data)
  hash : contextHash out (out.reg 10#5) =
    (messageBlocks message.bytes.data).foldl (fun h block => compress block h) initial

set_option maxRecDepth 8192 in
theorem wrapperFinal_data (s : CPU) (message : ByteList) (ready : SeedInitInput (seedWrapperInitEntry s))
    (update : UpdateReferenceResult (seedWrapperUpdateEntry s) (wrapperUpdateOut s message) message) :
    WrapperFinalData s (seedFinalizeEntered (wrapperFinalEntry s message)) message := by
  let updateCall := seedWrapperUpdateEntry s
  let inUpdate := seedUpdateEntered updateCall
  let afterUpdate := wrapperUpdateOut s message
  let before := wrapperFinalEntry s message
  let after := seedFinalizeEntered before
  have init := wrapperUpdate_initial s ready
  have earlier := wrapperUpdateEntry_view s ready
  have route := seedWrapperFinal_effect afterUpdate
  have base : updateCall.reg 2#5 = seedWrapperContext s := by
    have st := earlier.sp
    have actual := enter_stack updateCall 0
    unfold Crypto.Poly1305.RISCV64.reservedStack at actual
    change inUpdate.reg 2#5 = updateCall.reg 2#5 - 112#64 at actual
    have eq : updateCall.reg 2#5 - 112#64 = seedWrapperContext s - 112#64 := actual.symm.trans st
    simpa only [BitVec.sub_add_cancel] using congrArg (· + 112#64) eq
  have nextStack : before.reg 2#5 = seedWrapperContext s := route.1.sp.trans (update.abi.stack.trans base)
  have endBase : savedBase before = seedWrapperContext s - 112#64 := by rw [savedBase, nextStack]
  have ctx : after.reg 10#5 = seedWrapperContext s :=
    (seedFinalizeEntered_register before 10#5 (by decide)).trans (route.1.ctx.trans (update.abi.stack.trans base))
  have dst : after.reg 11#5 = s.reg 11#5 :=
    (seedFinalizeEntered_register before 11#5 (by decide)).trans
      (route.2.1.trans ((update.abi.saved 2).trans
        ((Crypto.SHA512Block.RISCV64.enter_keeps updateCall 0 9#5 (by decide)).symm.trans earlier.savedDst)))
  have same : after.reg 10#5 = inUpdate.reg 10#5 := ctx.trans earlier.ctx.symm
  have readByte (off : Nat) (fit : off < 200) :
      after.mem.cells (inUpdate.reg 10#5 + BitVec.ofNat 64 off) =
      afterUpdate.mem.cells (inUpdate.reg 10#5 + BitVec.ofNat 64 off) := by
    let p := inUpdate.reg 10#5 + BitVec.ofNat 64 off
    have apart : 104 ≤ (p - savedBase before).toNat := by
      change 104 ≤ (inUpdate.reg 10#5 + BitVec.ofNat 64 off - savedBase before).toNat
      rw [show inUpdate.reg 10#5 = seedWrapperContext s from earlier.ctx, endBase]
      exact belowCalleeSave _ off fit
    have store : after.mem = _ := (caller_enter_execution before 0).2.2
    have preserved : after.mem.cells p = before.mem.cells p := by
      rw [store]
      exact writeWords_outside _ _ _ 13 p apart
    exact preserved.trans (congrArg (fun m => m.cells p) route.1.mem)
  have word (off : Nat) (fit : off + 8 ≤ 200) :
      after.mem.read64 (inUpdate.reg 10#5 + BitVec.ofNat 64 off) =
      afterUpdate.mem.read64 (inUpdate.reg 10#5 + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readByte _ (by have := j.isLt; omega)
  refine ⟨ctx, dst, ?_, ?_, ?_⟩
  · rw [same, show 64#64 = BitVec.ofNat 64 64 from rfl, word 64 (by decide)]
    exact update.count
  · intro i fits
    have bound : i < 128 := by
      simp only [remainder_size] at fits
      exact fits.trans (Nat.mod_lt _ (by decide : 0 < 128))
    have baseAddr : seedBuffer after = contextBuffer inUpdate := by rw [seedBuffer, contextBuffer, same]
    have reads : after.mem.read8 (contextBuffer inUpdate + BitVec.ofNat 64 i) =
        afterUpdate.mem.read8 (contextBuffer inUpdate + BitVec.ofNat 64 i) := by
      apply read8_of_cell
      rw [contextBuffer, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact readByte _ (by omega)
    rw [baseAddr, reads]
    exact update.tail i fits
  · have rooted : contextHash after (after.reg 10#5) = contextHash afterUpdate (inUpdate.reg 10#5) := by
      apply stateWords_injective
      apply Vector.ext
      intro k fits
      let i : Fin 8 := ⟨k, fits⟩
      change (contextHash after (after.reg 10#5)).words.get i = (contextHash afterUpdate (inUpdate.reg 10#5)).words.get i
      rw [contextHash_word, contextHash_word, same, wordOffset, word (8 * i.val) (by have := i.isLt; omega)]
    exact rooted.trans (update.hash.trans (congrArg (fun value => (messageBlocks message.bytes.data).foldl
      (fun h block => compress block h) value) init.2))

end Crypto.SHA512OneShot.RISCV64
