import Proofs.SHA512OneShot.X86CallerFinalData

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList sha512InitialWord)
open Crypto.Reference.SHA512Block (initial)
open Crypto.Reference.SHA512Digest (messageBlocks stateWords_injective)
open Crypto.SHA512Block.X86_64 (wrapperInitEntry wrapperInitSite wrapperInitialized wrapperUpdateEntry updateSaved)
open Crypto.Ed25519.PublicKey.X86_64 (wrapperInitSite_view wrapperInitSite_memory call_operands seedWrapperInit_entryView
  updateSave_read)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside store64_outside savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta)

private theorem initWord {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (i : Fin 8) :
    Crypto.SHA512.X86_64.readIV (wrapperInitEntry s) i.val = sha512InitialWord i := by
  let entry := wrapperInitEntry s
  let start := wrapperInitSite s
  have initial := callerInitMemory call
  have shape := seedWrapperInit_entryView initial
  have caller := wrapperInitSite_view initial
  have placement := callerInitPlacement call
  have pool : Crypto.SHA512.X86_64.pool entry = base + 2448#64 := by
    rw [Crypto.SHA512.X86_64.pool, show entry.rip = _ from shape.pc, BitVec.add_assoc]
    rfl
  have push := (call_operands start 49#64 caller.live placement.call.canonical).2.2.2.2.2
  rw [Crypto.SHA512.X86_64.readIV, show Crypto.SHA512.X86_64.pool (wrapperInitEntry s) = _ from pool, ← call.image.initial i,
    byteView_read64]
  apply read64_eq_of_cells
  intro j
  let p := base + 2448#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have inside : (callMemory base s extent).image.Contains p := by
    unfold p
    rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 2448 = 2448#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.memory.imageValid _
      (by change 2448 + (8 * i.val + j.val) < 2512; have := i.isLt; have := j.isLt; omega)
  have away := call.memory.frame_outside (.inr (.inr inside))
  have save : 48 ≤ (p - (s.regs.get .rsp - 48#64)).toNat := by
    have locus : s.regs.get .rsp - 48#64 = s.regs.get .rsp - 1032#64 + 984#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [locus]
    exact Crypto.SHA512OneShot.frameOffset _ _ 984 1032 48 (by decide) (by decide) away
  have link : 8 ≤ (p - (start.regs.get .rsp - 8#64)).toNat := by
    rw [show start.regs.get .rsp = _ from caller.sp, BitVec.sub_sub]
    have locus : s.regs.get .rsp - (264#64 + 8#64) = s.regs.get .rsp - 1032#64 + 760#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [locus]
    exact Crypto.SHA512OneShot.frameOffset _ _ 760 1032 8 (by decide) (by decide) away
  apply congrArg (fun byte => some (none, byte))
  change entry.mem.read p = s.mem.read p
  rw [show entry.mem = _ from push, store64_outside _ _ _ _ link, wrapperInitSite_memory s call.running,
    ← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p save

set_option maxRecDepth 8192 in
theorem frontInitialHash {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) :
    readContext (callerBlockFront s) (s.regs.get .rsp - 264#64) = initial := by
  let front := callerBlockFront s
  let ctx := s.regs.get .rsp - 264#64
  let entry := wrapperUpdateEntry s
  have init := callerInitialized call
  have launch := callerUpdateEntry call
  have old := callerUpdateFront call
  obtain ⟨link, launched⟩ := launch.memory
  apply stateWords_injective
  apply Vector.ext
  intro k bound
  let i : Fin 8 := ⟨k, bound⟩
  change (readContext front ctx).words.get i = initial.words.get i
  rw [readContext_word]
  have initialBytes : (wrapperInitialized s).mem.readSize .q (ctx + BitVec.ofNat 64 (8 * i.val)) =
      initial.words.get i := by
    rw [byteView_read64, init.memory, writeWords_word _ _ _ 9 i.val (by have := i.isLt; omega) (by decide)]
    rw [Crypto.SHA512.X86_64.outputWord, if_pos i.isLt, initWord call i]
    exact (show ∀ i : Fin 8, sha512InitialWord i = initial.words.get i by decide +kernel) i
  rw [← initialBytes, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply congrArg (fun byte => some (none, byte))
  let p := ctx + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  change front.mem.read p = (wrapperInitialized s).mem.read p
  have countAway : 8 ≤ (p - (ctx + 64#64)).toNat := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
    exact (show ∀ i j : Fin 8, 8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 64#64).toNat
      by decide +kernel) i j
  have saves : savedBase entry = s.regs.get .rsp - 320#64 := by
    rw [savedBase, show entry.regs.get .rsp = _ from launch.stack, BitVec.sub_sub]
    rfl
  have belowSave : 48 ≤ (p - savedBase entry).toNat := by
    rw [saves]
    have addr : p = s.regs.get .rsp - 320#64 + BitVec.ofNat 64 (56 + (8 * i.val + j.val)) := by
      simp only [p, ctx, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-320#64) 56#64]
      rfl
    rw [addr, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    omega
  have belowLink : 8 ≤ (p - (s.regs.get .rsp - 272#64)).toNat := by
    have addr : p = s.regs.get .rsp - 272#64 + BitVec.ofNat 64 (8 + (8 * i.val + j.val)) := by
      simp only [p, ctx, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [← BitVec.add_assoc (-272#64) 8#64]
      rfl
    rw [addr, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    omega
  rw [show front.mem = _ from old.memory, store64_outside _ _ _ _ countAway, updateSave_read launch.live p belowSave,
    show entry.mem = _ from launched, store64_outside _ _ _ _ belowLink]

end Crypto.SHA512OneShot.X86_64
