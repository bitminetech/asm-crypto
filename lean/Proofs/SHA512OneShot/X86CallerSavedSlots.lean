import Proofs.SHA512OneShot.X86CallerFinalReturn

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.X86_64 (updateSaved wrapperUpdateEntry wrapperInitSite)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (address_delta caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem slotDelta (sp : Val) (width off : Nat) (h : 48 ≤ width)
    (bound : width - 48 + off < 2^64) :
    (sp - 48#64 + BitVec.ofNat 64 off - (sp - BitVec.ofNat 64 width)).toNat =
      width - 48 + off := by
  have adjust : sp - 48#64 + BitVec.ofNat 64 off =
      sp - BitVec.ofNat 64 width + BitVec.ofNat 64 (width - 48 + off) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    have sum : BitVec.ofNat 64 width = 48#64 + BitVec.ofNat 64 (width - 48) := by
      rw [← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      congr 1
      omega
    rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [adjust, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

set_option maxRecDepth 8192 in
theorem callerSavedSlot_byte {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (call : CallerEntry base s m extent auth) (off : Nat) (fits : off < 48) :
    (callerDigestDone s m).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off) =
      (wrapperInitSite s).mem.read (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off) := by
  let p := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 off
  have away (width size : Nat) (h : 48 ≤ width) (cap : width ≤ 1032)
      (lower : size ≤ width - 48) : size ≤ (p - (s.regs.get .rsp - BitVec.ofNat 64 width)).toNat := by
    rw [slotDelta _ _ _ h (by omega)]
    omega
  have bufBase (q : Val) : q - 264#64 + 72#64 = q - 192#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have countBase (q : Val) : q - 264#64 + 64#64 = q - 200#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have buf : 128 ≤ (p - (s.regs.get .rsp - 264#64 + 72#64)).toNat := by
    rw [bufBase]
    exact away 192 128 (by decide) (by decide) (by decide)
  have init := callerUpdateSaved_keepsSetup call p (away 272 8 (by decide) (by decide) (by decide))
    (away 264 72 (by decide) (by decide) (by decide)) (away 320 48 (by decide) (by decide) (by decide))
  let f := callerBlockFront s
  have front := callerUpdateFront call
  have stored : f.mem.read p = (wrapperInitSite s).mem.read p := by
    rw [show f.mem = _ from front.memory, store64_outside]
    · exact init
    · rw [countBase]
      exact away 200 8 (by decide) (by decide) (by decide)
  have body := updateBody_result f (messageBlocks m.bytes.data) (callerUpdateData call)
  have work : f.regs.get .rsp - 704#64 = s.regs.get .rsp - 1032#64 := by
    rw [show f.regs.get .rsp = _ from front.stack, BitVec.sub_sub]
    rfl
  have ctx : f.regs.get .rbx = s.regs.get .rsp - 264#64 := front.context
  have updated : (callerUpdateBody s m).mem.read p = f.mem.read p :=
    body.outside p (fun _ => by rw [work]; exact away 1032 704 (by decide) (by decide) (by decide))
      (by rw [ctx]; exact away 264 64 (by decide) (by decide) (by decide))
      (by rw [ctx]; exact (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 128))).trans buf)
  have saved := finalSave_keeps call p
    (away 272 8 (by decide) (by decide) (by decide)) (away 320 48 (by decide) (by decide) (by decide))
  have digest : 64 ≤ (p - s.regs.get .rsi).toNat := by
    apply caller_outside_delta (callMemory base s extent).digest call.memory.digestValid
    intro member
    apply call.memory.digestFrame p ⟨member, ?_⟩
    have coordinate : p = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 (984 + off) := by
      unfold p
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      congr 1
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [coordinate]
    exact caller_region_contains_offset _ call.memory.frameValid _ (by change 984 + off < 1032; omega)
  have final := callerDigest_frame call p (away 1032 704 (by decide) (by decide) (by decide))
    (away 264 64 (by decide) (by decide) (by decide)) buf digest
  exact final.byte.trans (saved.trans (updated.trans stored))

end Crypto.SHA512OneShot.X86_64
