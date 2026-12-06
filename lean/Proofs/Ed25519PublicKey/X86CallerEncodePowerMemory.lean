import Proofs.Ed25519PublicKey.X86CallerEncodeLocal
import Proofs.Ed25519PublicKey.X86CallerPowerFinish

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (address_delta)
open Crypto.X25519.Invert (exponentWord)

structure EncoderExponentMemory (auth : Authority) (p : Val) (s : Cpu) : Prop where
  read : FieldReadBytes auth p 32
  readonly : ∀ j < 32, ¬auth.writable (p + BitVec.ofNat 64 j)
  words : ∀ j : Fin 4, s.mem.readSize .q (p + BitVec.ofNat 64 (8 * j.val)) = exponentWord j.val

theorem EncoderExponentMemory.follow {windows root auth p s t}
    (table : EncoderExponentMemory auth p s) (path : LinkedPath windows root auth s t) :
    EncoderExponentMemory auth p t := by
  obtain ⟨_, trace⟩ := path
  refine ⟨table.read, table.readonly, ?_⟩
  intro j
  rw [← table.words j, Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro k
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (fun b : BitVec 8 => some (none, b))
    (trace.keepsReadOnly _ (table.readonly (8 * j.val + k.val) (by have := j.isLt; have := k.isLt; omega)))

theorem encoderPowerLinkedOffset (windows : Bool) (root : Val) :
    imageBase windows root .pointEncode + 1312#64 = imageBase windows root .fieldPower := by
  cases windows <;> simp only [imageBase, x86Profile, routineExtent, BitVec.add_assoc] <;> rfl

private theorem powerEncoderScratch (s : Cpu) (t : Cpu) (sp : t.regs.get .rsp = s.regs.get .rsp - 8#64) :
    (callerStack t 72#64 = encodeLocalFloor s + 80#64) ∧
    (callerStack t 72#64 - 80#64 = encodeLocalFloor s) ∧
    (savedBase t = encodeLocalFloor s + 152#64) := by
  have a : callerStack t 72#64 = encodeLocalFloor s + 80#64 := by
    rw [callerStack, sp]
    simp only [encodeLocalFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨a, ?_, ?_⟩
  · rw [a, BitVec.add_sub_cancel]
  · rw [savedBase, sp]
    simp only [encodeLocalFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

private theorem powerEncoderSourceAddress (s : Cpu) (mem : s.regs.get .rsi = s.regs.get .rsp + 224#64) :
    s.regs.get .rsi + 64#64 = encodeLocalFloor s + 496#64 := by
  rw [mem]
  simp only [encodeLocalFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem callerEncoder_powerMemory {windows root auth s}
    (w : EncoderLocalWindows auth s) (point : s.regs.get .rsi = s.regs.get .rsp + 224#64)
    (pc : s.rip = imageBase windows root .pointEncode + 14#64) (live : s.ms = none)
    (branch : CallerEncodeBranch .power (imageBase windows root .pointEncode) auth s)
    (power : loaded powerImage (imageBase windows root .fieldPower) (encodeCallEntry .power s))
    (powerCode : CodeAuthority powerImage (imageBase windows root .fieldPower) auth)
    (leaf : fieldLoaded .mul (imageBase windows root .fieldPower + 368#64) (encodeCallEntry .power s))
    (leafCode : CodeAuthority (fieldImage .mul) (imageBase windows root .fieldPower + 368#64) auth)
    (encoderCode : CodeAuthority encodeImage (imageBase windows root .pointEncode) auth)
    (table : EncoderExponentMemory auth (imageBase windows root .pointEncode + 2384#64) s) :
    CallerPowerMemory windows root auth (encodeCallEntry .power s) := by
  let called := encodeCallEntry .power s
  let base := imageBase windows root .pointEncode
  have args := encodeBranch_values branch live
  have main := powerEncoderScratch s called branch.stack
  have source : called.regs.get .rsi = encodeLocalFloor s + 496#64 :=
    args.left.trans (powerEncoderSourceAddress s point)
  have exponent : called.regs.get .rdx = base + 2384#64 := by
    rw [args.right, EncodeCall.secondInput, pc, BitVec.add_assoc]
    rfl
  have linkCanonical : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by
    rw [show called.mem.readSize .q (called.regs.get .rsp) = _ from branch.link]
    exact (encoderCode.code 39 (by decide +kernel)).1
  have tableAtCall := table.follow (encodeBranch_linked branch)
  have target : called.regs.get .rdi = s.regs.get .rsp := by
    rw [args.dest, EncodeCall.destination, BitVec.add_zero]
  have outPosition : s.regs.get .rsp = encodeLocalFloor s + 208#64 := by
    rw [encodeLocalFloor, BitVec.sub_add_cancel]
  refine ⟨⟨power, powerCode, branch.target.trans (encoderPowerLinkedOffset windows root),
    branch.native.live, ?_, ?_⟩, leaf, leafCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, linkCanonical⟩
  · rw [main.1]
    exact encoderWrite w 80 120 (by decide)
  · rw [source]
    exact encoderRead w 496 32 (by decide)
  · rw [main.2.1]
    simpa only [BitVec.add_zero] using encoderRead w 0 144 (by decide)
  · rw [main.2.1]
    simpa only [BitVec.add_zero] using encoderWrite w 0 144 (by decide)
  · rw [main.2.2]
    exact encoderRead w 152 56 (by decide)
  · rw [target, outPosition]
    exact encoderWrite w 208 32 (by decide)
  · rw [target, show called.regs.get .rsp = _ from branch.stack, BitVec.sub_add_cancel]
  · rw [exponent]
    exact tableAtCall.read
  · intro j fit
    rw [exponent]
    exact tableAtCall.readonly j fit
  · intro j
    rw [exponent]
    exact tableAtCall.words j
  · intro j
    have fit := j.isLt
    rw [source, main.2.2, BitVec.add_assoc, ← show BitVec.ofNat 64 496 = 496#64 from rfl, ← BitVec.ofNat_add]
    exact slotGap _ (496 + j.val) 152 (by omega) (by decide) 48 (by decide) (Or.inr (by omega))
  · intro j
    have fit := j.isLt
    rw [source, main.1, BitVec.add_assoc, ← show BitVec.ofNat 64 496 = 496#64 from rfl, ← BitVec.ofNat_add]
    exact slotGap _ (496 + j.val) 80 (by omega) (by decide) 32 (by decide) (Or.inr (by omega))

end Crypto.Ed25519.PublicKey.X86_64
