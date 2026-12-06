import Proofs.SHA512Block.RISCV64SeedWrapperData
import Proofs.SHA512OneShot.RISCV64UpdateBlocks

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (caller_enter_execution savedBase)
open Crypto.SHA512Block.RISCV64 (seedWrapperInitEntry seedWrapperInitReturn seedWrapperUpdateEntry
  SeedInitInput seedInitCall_result seedWrapperEntered seedWrapperUpdate_effect seedUpdateEntered
  seedWrapperInit_effect seedWrapperContext wrapperUpdateEntry_view enter_stack contextCount wordOffset)
open Crypto.Reference.SHA512Block (initial)
open Crypto.Reference.SHA512Digest (stateWords_injective)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (address_delta)

theorem belowCalleeSave (ctx : Addr) (offset : Nat) (fit : offset < 200) :
    104 ≤ (ctx + BitVec.ofNat 64 offset - (ctx - 112#64)).toNat := by
  have step : ctx + BitVec.ofNat 64 offset - (ctx - 112#64) = BitVec.ofNat 64 (offset + 112) := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 112#64,
      BitVec.sub_add_cancel, BitVec.add_comm ctx]
  rw [step, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8192 in
theorem wrapperUpdate_initial (s : CPU) (ready : SeedInitInput (seedWrapperInitEntry s)) :
    let entry := seedUpdateEntered (seedWrapperUpdateEntry s)
    entry.mem.read64 (contextCount entry) = 0#64 ∧ contextHash entry (entry.reg 10#5) = initial := by
  let entered := seedWrapperEntered s
  let init := seedWrapperInitEntry s
  let returned := seedWrapperInitReturn s
  let call := seedWrapperUpdateEntry s
  let entry := seedUpdateEntered call
  have initialized := seedInitCall_result init ready
  have after := seedWrapperUpdate_effect returned
  have passed := seedWrapperInit_effect entered
  have inside := wrapperUpdateEntry_view s ready
  have ctx : init.reg 10#5 = seedWrapperContext s := passed.1.ctx.trans (enter_stack s 208)
  have same : entry.reg 10#5 = init.reg 10#5 := inside.ctx.trans ctx.symm
  have saved : savedBase call = seedWrapperContext s - 112#64 := by
    have rsp : returned.reg 2#5 = seedWrapperContext s :=
      (initialized.kept 2#5 (by decide) (by decide)).trans (passed.1.sp.trans (enter_stack s 208))
    rw [savedBase, show call.reg 2#5 = _ from after.1.sp, rsp]
  have noStore (p : Addr) (off : Nat) (fit : off < 72)
      (pAddr : p = init.reg 10#5 + BitVec.ofNat 64 off) : entry.mem.cells p = returned.mem.cells p := by
    have mem := (caller_enter_execution call 0).2.2
    have outside : 104 ≤ (p - savedBase call).toNat := by
      rw [pAddr, saved, ctx]
      exact belowCalleeSave _ off (by omega)
    have frame : entry.mem.cells p = call.mem.cells p := by
      change (Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerEnter 0) call).mem.cells p = _
      rw [mem]
      exact writeWords_outside _ _ _ 13 p outside
    exact frame.trans (congrArg (fun m => m.cells p) after.1.mem)
  have word (off : Nat) (fit : off + 8 ≤ 72) :
      entry.mem.read64 (init.reg 10#5 + BitVec.ofNat 64 off) =
        returned.mem.read64 (init.reg 10#5 + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply noStore _ (off + j.val) (by have := j.isLt; omega)
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨?_, ?_⟩
  · change entry.mem.read64 (entry.reg 10#5 + 64#64) = 0#64
    rw [same, show 64#64 = BitVec.ofNat 64 64 from rfl, word 64 (by decide)]
    exact initialized.zero
  · apply stateWords_injective
    apply Vector.ext
    intro i within
    let j : Fin 8 := ⟨i, within⟩
    change (contextHash entry (entry.reg 10#5)).words.get j = initial.words.get j
    rw [contextHash_word, same, wordOffset, word (8 * j.val) (by have := j.isLt; omega)]
    exact initialized.words j

end Crypto.SHA512OneShot.RISCV64
