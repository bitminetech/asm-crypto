import Proofs.Ed25519PublicKey.RISCV64CallerEncodeFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (address_delta write64_cells_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

private theorem encoderSaved_shape (s : CPU) : encodeSaved s =
    execute [Crypto.Poly1305.RISCV64.scalar (.add 8 0 10) 2,
      Crypto.Poly1305.RISCV64.scalar (.add 9 0 11) 2] (execute (callerEnter 96) s) := by
  unfold encodeSaved encodeEntryCode
  rw [execute_append]

private theorem encoderSaveArgs_mem (s : CPU) :
    (execute [Crypto.Poly1305.RISCV64.scalar (.add 8 0 10) 2,
      Crypto.Poly1305.RISCV64.scalar (.add 9 0 11) 2] s).mem = s.mem := rfl

theorem encoderSaved_cells (s : CPU) :
    (encodeSaved s).mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (savedBase s)
      (fun i => s.reg (frameSlot i).register) 13 :=
  (congrArg CPU.mem (encoderSaved_shape s)).trans
    ((encoderSaveArgs_mem (execute (callerEnter 96) s)).trans (caller_enter_execution s 96).2.2)

structure CallerEncodeBounds (s : CPU) : Prop where
  point : s.reg 11#5 = s.reg 2#5 + 64#64
  output : ∀ i : Fin 208,
    32 ≤ (reservedStack s 96 + BitVec.ofNat 64 i.val - s.reg 10#5).toNat

set_option maxRecDepth 8192 in
def encoderFinish_fromBounds (s : CPU) (flow : EncoderBodyFlow s) (bounds : CallerEncodeBounds s) :
    StackOutputAccess (signReady (encodeCanonicalY s)) 64 := by
  have sign := signReady_result (encodeCanonicalY s)
  refine ⟨fun i j => ?_⟩
  rw [sign.2.2.2, sign.2.2.1, flow.afterFreezeY.stack, flow.afterFreezeY.destination]
  rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact bounds.output ⟨64 + (8 * i.val + j.val), by have := i.isLt; have := j.isLt; omega⟩

set_option maxRecDepth 8192 in
theorem encoderFinish_keeps (s : CPU) (ready : StackOutputAccess (signReady s) 64)
    (p : Addr) (away : 32 ≤ (p - s.reg 8#5).toNat) :
    (execute encodeFinishCode s).mem.cells p = s.mem.cells p := by
  have last : 8 ≤ (p - (s.reg 8#5 + 24#64)).toNat :=
    outsideSubspan p (s.reg 8#5) 32 24 8 (by decide) (by decide) away
  rw [encodeFinish_memory s ready, write64_cells_outside _ _ _ _ last]
  exact writeWords_outside _ _ _ _ _ away

private theorem saveSlotAddr (s : CPU) (i : Fin 13) (j : Fin 8) :
    savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      reservedStack s 96 + BitVec.ofNat 64 (96 + 8 * i.val + j.val) := by
  have shift (sp : Addr) : sp - 112#64 = sp - 208#64 + 96#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [savedBase, reservedStack, show BitVec.ofNat 64 (112 + 96) = 208#64 from rfl, shift]
  simp only [BitVec.add_assoc, BitVec.ofNat_add]

private theorem slotOutsideBody (s : CPU) (i : Fin 13) (j : Fin 8) :
    336 ≤ (reservedStack s 96 + BitVec.ofNat 64 (96 + 8 * i.val + j.val) -
      (reservedStack s 96 - 240#64)).toNat := by
  let sp := reservedStack s 96
  have eq (p : Addr) (n : Nat) :
      p + BitVec.ofNat 64 n = p - 240#64 + (240#64 + BitVec.ofNat 64 n) := by
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [eq, address_delta]
  have total := i.isLt
  have byte := j.isLt
  rw [← show BitVec.ofNat 64 240 = 240#64 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

private theorem encoderStoredShape (s : CPU) : encodeStored s = execute encodeFinishCode (encodeCanonicalY s) := rfl

attribute [local irreducible] encodeStored encodeCanonicalY encodeSaved execute

private theorem encoderFrameWord (s u : CPU)
    (kept : ∀ (i : Fin 13) (j : Fin 8),
      u.mem.cells (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
      (encodeSaved s).mem.cells (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val))
    (i : Fin 13) :
    u.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have same := read64_eq_of_cells (savedBase s + BitVec.ofNat 64 (8 * i.val)) (kept i)
  have saved : (encodeSaved s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
    rw [encoderSaved_cells, ← (caller_enter_execution s 96).2.2]
    exact caller_enter_saved s 96 i
  exact same.trans saved

set_option maxRecDepth 8192 in
theorem encoderFrameCell (s : CPU) (f : EncoderBodyFlow s) (data : CallerEncodeBounds s)
    (a : EncoderOperands s) (power : PowerInputCopyGeometry (encodePowerEntry s))
    (powerEven : (encodePowerEntry s).pc.toNat % 2 = 0)
    (xEven : ((encodeXEntry s).reg 1#5).toNat % 2 = 0)
    (yEven : ((encodeYEntry s).reg 1#5).toNat % 2 = 0)
    (p : Addr) (body : 336 ≤ (p - (reservedStack s 96 - 240#64)).toNat)
    (emit : 32 ≤ (p - s.reg 10#5).toNat) :
    (encodeStored s).mem.cells p = (encodeSaved s).mem.cells p := by
  rw [encoderStoredShape]
  have stop : 32 ≤ (p - (encodeCanonicalY s).reg 8#5).toNat := by rw [f.afterFreezeY.destination]; exact emit
  exact (encoderFinish_keeps _ (encoderFinish_fromBounds s f data) p stop).trans
    (encoderBody_preservesCell s a power powerEven xEven yEven p body)

set_option maxRecDepth 8192 in
theorem callerEncoder_abi (s : CPU) (f : EncoderBodyFlow s) (data : CallerEncodeBounds s)
    (powerEven : (encodePowerEntry s).pc.toNat % 2 = 0)
    (xEven : ((encodeXEntry s).reg 1#5).toNat % 2 = 0) (yEven : ((encodeYEntry s).reg 1#5).toNat % 2 = 0)
    (link : (s.reg 1#5).toNat % 2 = 0) : PointCoreABI s (encodeReturned s) := by
  have a := encoderOperands_fromFlow s f
  have power := encoderPowerGeometry s f a data.point
  have stack : (encodeStored s).reg 2#5 = reservedStack s 96 := by
    rw [encoderStoredShape]
    exact (execute_keeps_register encodeFinishCode (encodeCanonicalY s) 2#5 (by decide +kernel)).trans f.afterFreezeY.stack
  have keep (i : Fin 13) (j : Fin 8) :
      (encodeStored s).mem.cells (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
      (encodeSaved s).mem.cells (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
    rw [saveSlotAddr]
    exact encoderFrameCell s f data a power powerEven xEven yEven _ (slotOutsideBody s i j)
      (data.output ⟨96 + 8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩)
  exact callReturn_abi s (encodeStored s) 96 stack ⟨link, encoderFrameWord s (encodeStored s) keep⟩

end Crypto.Ed25519.PublicKey.RISCV64
