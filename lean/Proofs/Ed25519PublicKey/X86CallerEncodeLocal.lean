import Proofs.Ed25519PublicKey.X86CallerEncodeOperands
import Proofs.Ed25519PublicKey.X86CallerFreeze
import Proofs.Ed25519PublicKey.X86CallerPointLink

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (stackBase SpanOutside)
open Crypto.ARM64.Imported (address_delta)

def encodeLocalFloor (s : Cpu) : Val := s.regs.get .rsp - 208#64

structure EncoderLocalWindows (auth : Authority) (s : Cpu) : Prop where
  read : FieldReadBytes auth (encodeLocalFloor s) 560
  write : FieldWriteBytes auth (encodeLocalFloor s) 360

theorem EncoderLocalWindows.follow {auth s t} (windows : EncoderLocalWindows auth s)
    (same : t.regs.get .rsp = s.regs.get .rsp) : EncoderLocalWindows auth t := by
  have eq : encodeLocalFloor t = encodeLocalFloor s := congrArg (· - 208#64) same
  exact ⟨eq.symm ▸ windows.read, eq.symm ▸ windows.write⟩

theorem encoderRead {auth s} (w : EncoderLocalWindows auth s) (off k : Nat) (fit : off + k ≤ 560) :
    FieldReadBytes auth (encodeLocalFloor s + BitVec.ofNat 64 off) k := by
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact w.read (off + j) (by omega)

theorem encoderWrite {auth s} (w : EncoderLocalWindows auth s) (off k : Nat) (fit : off + k ≤ 360) :
    FieldWriteBytes auth (encodeLocalFloor s + BitVec.ofNat 64 off) k := by
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact w.write (off + j) (by omega)

private theorem encoderFloorAddress (s : Cpu) (off : Nat) : s.regs.get .rsp + BitVec.ofNat 64 off =
    encodeLocalFloor s + BitVec.ofNat 64 (208 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, encodeLocalFloor, show BitVec.ofNat 64 208 = 208#64 from rfl,
    BitVec.sub_add_cancel]

theorem encoderLinkAddress (s : Cpu) : s.regs.get .rsp - 8#64 = encodeLocalFloor s + 200#64 := by
  simp only [encodeLocalFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem encoderLinkWrite {auth s} (w : EncoderLocalWindows auth s) :
    FieldWriteBytes auth (s.regs.get .rsp - 8#64) 8 := by
  rw [encoderLinkAddress s]
  exact encoderWrite w 200 8 (by decide)

theorem encoderLinkRead {auth s} (w : EncoderLocalWindows auth s) :
    FieldReadBytes auth (s.regs.get .rsp - 8#64) 8 := by
  rw [encoderLinkAddress s]
  exact encoderRead w 200 8 (by decide)

theorem encodeBranch_linked {windows root auth call s}
    (branch : CallerEncodeBranch call (imageBase windows root .pointEncode) auth s) :
    LinkedPath windows root auth s (encodeCallEntry call s) := by
  have first : LinkedPath windows root auth s (encodeCallReady call s) :=
    LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) (MachineSeedPath.fragment branch.args)
  have second : LinkedPath windows root auth (encodeCallReady call s) (encodeCallEntry call s) :=
    LinkedPath.fromCall (routine := .pointEncode) (fun _ => rfl) branch.native
  exact first.trans second

private theorem encoderScratch (s : Cpu) :
    s.regs.get .rsp - 80#64 = encodeLocalFloor s + 128#64 := by
  simp only [encodeLocalFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem encoderFieldLinkApart (s : Cpu) (off : Nat) (fit : off = 32 ∨ off = 64) :
    ∀ j : Fin 8, 32 ≤ (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j.val -
      (s.regs.get .rsp + BitVec.ofNat 64 off)).toNat := by
  intro j
  rw [encoderLinkAddress, encoderFloorAddress, BitVec.add_assoc, ← show BitVec.ofNat 64 200 = 200#64 from rfl, ← BitVec.ofNat_add]
  exact slotGap _ (200 + j.val) (208 + off) (by have := j.isLt; omega) (by omega) 32 (by decide) (Or.inl (by omega))

private theorem encoderFieldOperandApart (s : Cpu) (off : Nat) (fit : off ≤ 256) :
    SpanOutside (s.regs.get .rsp + BitVec.ofNat 64 off) (s.regs.get .rsp - 80#64) := by
  intro i j
  rw [encoderFloorAddress, encoderScratch, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slotGap _ (208 + off + (8 * i.val + j.val)) 128 (by have := i.isLt; have := j.isLt; omega)
    (by decide) 64 (by decide) (Or.inr (by omega))

private theorem affineLeftAddress (c : EncodeCall) (a : c = .affineX ∨ c = .affineY) (s : Cpu)
    (point : s.regs.get .rbp = s.regs.get .rsp + 224#64) :
    c.firstInput s = encodeLocalFloor s + BitVec.ofNat 64 (if c = .affineX then 432 else 464) := by
  rcases a with rfl | rfl
  · rw [EncodeCall.firstInput, point]
    exact encoderFloorAddress s 224
  · rw [EncodeCall.firstInput, point, BitVec.add_assoc]
    exact encoderFloorAddress s 256

private theorem encoderDstAddress (c : EncodeCall) (a : c ≠ .power) (s : Cpu) :
    c.destination s = s.regs.get .rsp + BitVec.ofNat 64 (if c = .affineX ∨ c = .freezeX then 32 else 64) := by
  cases c <;> first | exact (a rfl).elim | rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerEncoder_affine {call base auth s} (which : call = .affineX ∨ call = .affineY)
    (w : EncoderLocalWindows auth s) (point : s.regs.get .rbp = s.regs.get .rsp + 224#64)
    (branch : CallerEncodeBranch call base auth s) (live : s.ms = none)
    (text : fieldLoaded .mul (base + call.target) (encodeCallEntry call s))
    (code : CodeAuthority (fieldImage .mul) (base + call.target) auth)
    (encoder : CodeAuthority encodeImage base auth) :
    FieldCallMemory .mul (base + call.target) auth (encodeCallEntry call s) := by
  let entered := encodeCallEntry call s
  let off := if call = .affineX ∨ call = .freezeX then 32 else 64
  have offValid : off = 32 ∨ off = 64 := by dsimp [off]; split <;> simp
  have args := encodeBranch_values branch live
  have notPower : call ≠ .power := by rintro rfl; simp at which
  have right : entered.regs.get .rdx = s.regs.get .rsp := by
    rw [args.right]
    rcases which with rfl | rfl <;> rfl
  have target : entered.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 off :=
    args.dest.trans (encoderDstAddress call notPower s)
  have scratch : stackBase entered = s.regs.get .rsp - 80#64 := by
    rw [stackBase, show entered.regs.get .rsp = _ from branch.stack, BitVec.sub_sub]
    rfl
  have left : entered.regs.get .rsi = encodeLocalFloor s + BitVec.ofNat 64 (if call = .affineX then 432 else 464) :=
    args.left.trans (affineLeftAddress call which s point)
  refine ⟨text, code, branch.target, branch.native.live, ?_, ?_, ?_, branch.stack.symm ▸ encoderLinkRead w,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left]
    exact encoderRead w _ 32 (by split <;> decide)
  · have pos := encoderFloorAddress s 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at pos
    rw [right, pos]
    exact encoderRead w 208 32 (by decide)
  · rw [target, encoderFloorAddress]
    exact encoderWrite w _ 32 (by rcases offValid with h | h <;> rw [h] <;> decide)
  · rw [branch.link]
    exact (encoder.code (call.offset + 5) (by rcases which with rfl | rfl <;> decide +kernel)).1
  · intro j
    rw [branch.stack, target]
    exact encoderFieldLinkApart s off offValid j
  · intro _
    rw [scratch, encoderScratch]
    exact encoderRead w 128 64 (by decide)
  · intro _
    rw [scratch, encoderScratch]
    exact encoderWrite w 128 64 (by decide)
  · intro _
    have ptr (d : call = .affineX) : entered.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 224 := by
      rw [args.left, d, EncodeCall.firstInput, point]
    have second (d : call = .affineY) : entered.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 256 := by
      rw [args.left, d, EncodeCall.firstInput, point, BitVec.add_assoc]
      rfl
    rw [scratch]
    rcases which with d | d
    · rw [ptr d]; exact encoderFieldOperandApart s 224 (by decide)
    · rw [second d]; exact encoderFieldOperandApart s 256 (by decide)
  · intro _
    rw [right, scratch]
    have readonly := encoderFieldOperandApart s 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at readonly
    exact readonly

set_option maxRecDepth 8192 in
theorem callerEncoder_freeze {call base auth s} (which : call = .freezeX ∨ call = .freezeY)
    (w : EncoderLocalWindows auth s)
    (branch : CallerEncodeBranch call base auth s) (live : s.ms = none)
    (text : Crypto.Ed25519.Freeze.X86_64.loaded freezeImage (base + call.target) (encodeCallEntry call s))
    (code : CodeAuthority freezeImage (base + call.target) auth) (encoder : CodeAuthority encodeImage base auth) :
    FreezeCallerMemory (base + call.target) auth (encodeCallEntry call s) := by
  let entered := encodeCallEntry call s
  let off := if call = .affineX ∨ call = .freezeX then 32 else 64
  have offValid : off = 32 ∨ off = 64 := by dsimp [off]; split <;> simp
  have args := encodeBranch_values branch live
  have notPower : call ≠ .power := by rintro rfl; simp at which
  have source : entered.regs.get .rsi = call.destination s := by
    rw [args.left]
    rcases which with rfl | rfl <;> rfl
  have target : entered.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 off :=
    args.dest.trans (encoderDstAddress call notPower s)
  have transfer : FieldReturn entered := by
    refine ⟨?_, ?_⟩
    · rw [show entered.mem.readSize .q (entered.regs.get .rsp) = _ from branch.link]
      exact (encoder.code (call.offset + 5) (by rcases which with rfl | rfl <;> decide +kernel)).1
    · intro j
      rw [show entered.regs.get .rsp = _ from branch.stack, target]
      exact encoderFieldLinkApart s off offValid j
  refine ⟨text, code, branch.target, branch.native.live, ?_, ?_, branch.stack.symm ▸ encoderLinkRead w, transfer⟩
  · rw [source, encoderDstAddress call notPower, encoderFloorAddress]
    exact encoderRead w (208 + off) 32 (by rcases offValid with h | h <;> rw [h] <;> decide)
  · rw [target, encoderFloorAddress]
    exact encoderWrite w _ 32 (by rcases offValid with h | h <;> rw [h] <;> decide)

end Crypto.Ed25519.PublicKey.X86_64
