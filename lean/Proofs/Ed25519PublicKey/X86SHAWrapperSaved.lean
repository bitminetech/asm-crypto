import Proofs.Ed25519PublicKey.X86SHAInitialHash

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView_read)
open Crypto.ARM64.Imported (read8_of_cell)

private theorem wrapFrameGap (sp off : Val) (i : Fin 432) :
    (sp - 48#64 + BitVec.ofNat 64 i.val - (sp + off)).toNat =
      ((-48#64) + BitVec.ofNat 64 i.val - off).toNat := by
  have cancel (a b c : Val) : a + b - (a + c) = b - c := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      a + b = b + a := BitVec.add_comm _ _
      _ = ((b - c) + c) + a := by rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [BitVec.sub_eq_add_neg sp 48#64, BitVec.add_assoc, cancel]

private theorem wrapperInitEntry_frameMemory {base auth sha}
    (admit : SeedWrapperInitMemory base auth sha) (i : Fin 432) :
    (wrapperInitEntry sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  let ready := wrapperInitSite sha
  let p := sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val
  have state := wrapperInitSite_view admit
  have seen := seedWrapperInit_placement admit
  have detail := call_operands ready 49#64 state.live seen.call.canonical
  rw [show (wrapperInitEntry sha).mem = _ from detail.2.2.2.2.2, state.sp,
    BitVec.sub_sub, BitVec.sub_eq_add_neg (sha.regs.get .rsp)]
  apply store64_outside
  change 8 ≤ (p - (sha.regs.get .rsp + (-272#64))).toNat
  rw [show (p - (sha.regs.get .rsp + (-272#64))).toNat = _ from wrapFrameGap (sha.regs.get .rsp) (-272#64) i]
  exact (show ∀ i : Fin 432, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-272#64)).toNat by decide +kernel) i

private theorem wrapperInitialized_keepsFrame {base auth sha} (admit : SeedWrapperInitMemory base auth sha)
    (ref : SeedInitReferenceRead base sha) (i : Fin 432) :
    (wrapperInitialized sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitEntry sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  rw [← byteView_read, ← byteView_read, (seedWrapper_initializedView admit ref).memory]
  apply read8_of_cell
  apply writeWords_outside
  rw [BitVec.sub_eq_add_neg (sha.regs.get .rsp) 264#64, wrapFrameGap]
  exact (show ∀ i : Fin 432, 72 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-264#64)).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
private theorem wrapperUpdated_keepsFrame {base auth sha link} (entered : WrapperUpdateEntryView base sha)
    (data : SeedUpdateData (wrapperUpdateEntry sha))
    (front : SHAUpdateCopyFront (base + 176#64) auth (wrapperUpdateEntry sha))
    (returned : SeedUpdateReturnedView (wrapperUpdateEntry sha) link) (i : Fin 432) :
    (wrapperUpdated sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitialized sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  let p := sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val
  have stable : (wrapperUpdated sha).mem.read p = (wrapperUpdateEntry sha).mem.read p := by
    rw [show (wrapperUpdated sha).mem = _ from returned.memory]
    apply updateCopied_keepsRead data front p
    · rw [savedBase, entered.stack, BitVec.sub_sub, BitVec.sub_eq_add_neg (sha.regs.get .rsp), wrapFrameGap]
      exact (show ∀ i : Fin 432, 48 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-320#64)).toNat by decide +kernel) i
    · rw [entered.ctx, BitVec.sub_eq_add_neg (sha.regs.get .rsp), BitVec.add_assoc (sha.regs.get .rsp), wrapFrameGap]
      exact (show ∀ i : Fin 432, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-200#64)).toNat by decide +kernel) i
    · rw [entered.ctx, BitVec.sub_eq_add_neg (sha.regs.get .rsp), BitVec.add_assoc (sha.regs.get .rsp), wrapFrameGap]
      exact (show ∀ i : Fin 432, 32 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-192#64)).toNat by decide +kernel) i
  obtain ⟨_, pushed⟩ := entered.memory
  refine stable.trans ?_
  rw [pushed]
  apply store64_outside
  rw [BitVec.sub_eq_add_neg (sha.regs.get .rsp) 272#64, show (p - (sha.regs.get .rsp + (-272#64))).toNat = _ from
    wrapFrameGap (sha.regs.get .rsp) (-272#64) i]
  exact (show ∀ i : Fin 432, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-272#64)).toNat by decide +kernel) i

set_option maxRecDepth 8192 in
theorem wrapperFinalEntry_keepsCallerCells {base auth sha link} (admit : SeedWrapperInitMemory base auth sha)
    (ref : SeedInitReferenceRead base sha) (entered : WrapperUpdateEntryView base sha)
    (data : SeedUpdateData (wrapperUpdateEntry sha))
    (front : SHAUpdateCopyFront (base + 176#64) auth (wrapperUpdateEntry sha))
    (returned : SeedUpdateReturnedView (wrapperUpdateEntry sha) link)
    (dispatch : SeedWrapperFinalDispatch base auth sha) (i : Fin 432) :
    (wrapperFinalEntry sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  let p := sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val
  have stable : (wrapperFinalEntry sha).mem.read p = (wrapperUpdated sha).mem.read p := by
    rw [seedWrapper_finalEntryMemory dispatch returned.live, dispatch.stack]
    apply store64_outside
    rw [BitVec.sub_eq_add_neg (sha.regs.get .rsp) 272#64,
      show (p - (sha.regs.get .rsp + (-272#64))).toNat = _ from wrapFrameGap (sha.regs.get .rsp) (-272#64) i]
    exact (show ∀ i : Fin 432, 8 ≤ ((-48#64) + BitVec.ofNat 64 i.val - (-272#64)).toNat by decide +kernel) i
  exact stable.trans ((wrapperUpdated_keepsFrame entered data front returned i).trans
    ((wrapperInitialized_keepsFrame admit ref i).trans (wrapperInitEntry_frameMemory admit i)))

theorem wrapperFinalEntry_keepsFrame {base auth sha link} (admit : SeedWrapperInitMemory base auth sha)
    (ref : SeedInitReferenceRead base sha) (entered : WrapperUpdateEntryView base sha)
    (data : SeedUpdateData (wrapperUpdateEntry sha))
    (front : SHAUpdateCopyFront (base + 176#64) auth (wrapperUpdateEntry sha))
    (returned : SeedUpdateReturnedView (wrapperUpdateEntry sha) link)
    (dispatch : SeedWrapperFinalDispatch base auth sha) (i : Fin 184) :
    (wrapperFinalEntry sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) :=
  wrapperFinalEntry_keepsCallerCells admit ref entered data front returned dispatch ⟨i.val, by have := i.isLt; omega⟩

end Crypto.Ed25519.PublicKey.X86_64
