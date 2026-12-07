import Proofs.Ed25519PublicKey.X86ExpandHashEntryData
import Proofs.SHA512Blocks.X86OrdinarySeed

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.ARM64.Imported (address_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.SHA512Blocks.X86_64.Caller (seedDescriptor)

private theorem argsMemory (u : Cpu) (running : u.ms = none) :
    (run expandHashArgs u).mem = u.mem := by
  simp [expandHashArgs, step, Cpu.stopped, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]

private theorem shaDescriptorAboveLink (sp : Val) (j : Nat) (fit : j < 8) :
    8 ≤ (sp - 120#64 + BitVec.ofNat 64 j - (sp - 128#64)).toNat := by
  have same : sp - 120#64 = sp - 128#64 + 8#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [same, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + j < 2^64 by omega)]
  omega

set_option maxRecDepth 8192 in
theorem expandHashEntry_size {windows base auth s} (p : ExpandPrefixPlacement windows base auth s)
    (ready : ExpandSeedSnapshot s) :
    (expandSHAEntry windows s).mem.readSize .q ((expandSHAEntry windows s).regs.get .rdi) = 56#64 := by
  let call := expandSHAEntry windows s
  let src := s.regs.get .rsp - 120#64
  have before := expandPrefix_control s ready.live
  have info := expandHashEntry_data p ready
  have called := call_operands (expandCallSite s) (hashOffset windows - 89#64) p.call.live p.call.canonical
  have memory : call.mem = (expandPayload s).mem.writeSize .q (s.regs.get .rsp - 128#64)
      ((expandCallSite s).rip + 5#64) := by
    change (step (Crypto.SHA512Block.X86_64.seedCall (hashOffset windows - 89#64)) (expandCallSite s)).mem = _
    rw [called.2.2.2.2.2, show (expandCallSite s).mem = _ from argsMemory (expandPayload s) before.payloadLive,
      before.readyStack, BitVec.sub_sub]
    rfl
  have word : call.mem.readSize .q src = (expandPayload s).mem.readSize .q src :=
    Mem.readN_congr _ _ _ 8 (fun j fit =>
      (congrArg (fun m : Mem => m.read (src + BitVec.ofNat 64 j)) memory).trans
        (store64_outside _ _ _ _ (shaDescriptorAboveLink (s.regs.get .rsp) j fit)))
  have size := expandPayload_headerWords s ready.toExpandDescriptorRead ⟨0, by decide⟩
  exact (congrArg (call.mem.readSize .q) info.descriptor).trans
    (word.trans (by simpa only [Nat.mul_zero, BitVec.add_zero] using size))

set_option maxRecDepth 8192 in
theorem expandHashEntry_encoded {windows base auth s seed}
    (p : ExpandPrefixPlacement windows base auth s) (ready : ExpandSeedSnapshot s)
    (bytes : ∀ i : Fin 32, s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    EncodedByteList (byteView (expandSHAEntry windows s).mem) ((expandSHAEntry windows s).regs.get .rdi)
      (seedDescriptor seed) := by
  let call := expandSHAEntry windows s
  have data := expandHashEntry_data p ready
  refine ⟨(byteView_read64 _ _).symm.trans (expandHashEntry_size p ready), (byteView_read64 _ _).symm.trans data.offset, ?_, ?_⟩
  · have size : (seedDescriptor seed).bytes.size = 32 := by simp [seedDescriptor]
    simpa only [size] using (byteView_read64 call.mem (call.regs.get .rdi + 16#64)).symm.trans data.length
  · intro i
    have range : (seedDescriptor seed).bytes.size = 32 := by simp [seedDescriptor]
    let j : Fin 32 := ⟨i.val, range ▸ i.isLt⟩
    have suffix : call.regs.get .rdi + BitVec.ofNat 64 ((seedDescriptor seed).offset + i.val) =
        call.regs.get .rdi + 24#64 + BitVec.ofNat 64 j.val := by
      change call.regs.get .rdi + BitVec.ofNat 64 (24 + i.val) = _
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [byteView_read, suffix]
    exact (data.seed j).trans ((bytes j).trans (by
      change (seed[i.val]).toBitVec = (⟨seed.toArray⟩ : ByteArray)[i.val]!.toBitVec
      have fit : i.val < (⟨seed.toArray⟩ : ByteArray).size := by exact i.isLt
      rw [getElem!_pos (⟨seed.toArray⟩ : ByteArray) i.val fit]
      rfl))

end Crypto.Ed25519.PublicKey.X86_64.Rebound
