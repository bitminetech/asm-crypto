import Proofs.Ed25519PointEncode.X86FieldTail
import Proofs.Ed25519FeMul.X86Ambient

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add (fieldRegion)
open Crypto.X25519.Mul.X86_64 (stackBase)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)

local notation "mulLeft" => Crypto.Ed25519.FeMul.X86_64.leftAddr
local notation "mulRight" => Crypto.Ed25519.FeMul.X86_64.rightAddr
local notation "mulOutput" => Crypto.Ed25519.FeMul.X86_64.resultAddr
local notation "mulScratch" => Crypto.Ed25519.FeMul.X86_64.scratchRegion
local notation "mulReturn" => Crypto.Ed25519.FeMul.X86_64.stackRegion
local notation "freezeInput" => Crypto.Ed25519.Freeze.X86_64.inputAddr
local notation "freezeOutput" => Crypto.Ed25519.Freeze.X86_64.resultAddr

def multiplyStage (x : Bool) : FieldStage := if x then .multiplyX else .multiplyY
def freezeStage (x : Bool) : FieldStage := if x then .freezeX else .freezeY
def pointOffset (x : Bool) : Nat := if x then 0 else 32
def looseOffset (x : Bool) : Nat := if x then 272 else 304
def canonicalOffset (x : Bool) : Nat := if x then 240 else 272

set_option maxRecDepth 12000 in
private theorem localSlice (s : Cpu) (off n : Nat) :
    slice (stackRegion s) off n = ⟨s.regs.get .rsp - 152#64 + BitVec.ofNat 64 (off - 240), n⟩
    ∨ off < 240 := by
  by_cases h : 240 ≤ off
  · left
    unfold slice stackRegion
    congr 1
    have same : BitVec.ofNat 64 off = 240#64 + BitVec.ofNat 64 (off - 240) := by
      rw [← show BitVec.ofNat 64 240 = 240#64 from rfl, ← BitVec.ofNat_add,
        Nat.add_sub_of_le h]
    have adjusted : s.regs.get .rsp - 392#64 + 240#64 = s.regs.get .rsp - 152#64 := by bv_omega
    rw [same, ← BitVec.add_assoc, adjusted]
  · exact .inr (by omega)

theorem FieldTail.callStack {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) : (stage.called s).regs.get .rsp = c.cpu.regs.get .rsp - 160#64 := by
  rw [tail.calledView.stack, tail.stack, BitVec.sub_sub]
  rfl

theorem FieldTail.linkArea {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (tail : FieldTail c stage s) :
    mulReturn (stage.called s) = slice (stackRegion c.cpu) 232 8 := by
  unfold Crypto.Ed25519.FeMul.X86_64.stackRegion Crypto.Ed25519.FeMul.X86_64.stackAddr
  rw [tail.callStack]
  unfold slice stackRegion
  congr 1
  change c.cpu.regs.get .rsp - 160#64 = c.cpu.regs.get .rsp - 392#64 + 232#64
  bv_omega

theorem multiplyScratch {base : Val} {c : Invocation base} {s : Cpu} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    mulScratch ((multiplyStage x).called s) = slice (stackRegion c.cpu) 160 72 := by
  unfold Crypto.Ed25519.FeMul.X86_64.scratchRegion stackBase
  rw [tail.callStack]
  unfold slice stackRegion
  congr 1
  change c.cpu.regs.get .rsp - 160#64 - 72#64 = c.cpu.regs.get .rsp - 392#64 + 160#64
  bv_omega

theorem multiplyLeft {base : Val} {c : Invocation base} {s : Cpu} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    fieldRegion (mulLeft ((multiplyStage x).called s)) = slice (inputRegion c.cpu) (pointOffset x) 32 := by
  unfold Crypto.Ed25519.FeMul.X86_64.leftAddr
  rw [tail.calledView.left]
  cases x <;> simp [multiplyStage, FieldStage.left, tail.point, pointOffset, slice, fieldRegion]

theorem multiplyRight {base : Val} {c : Invocation base} {s : Cpu} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    fieldRegion (mulRight ((multiplyStage x).called s)) = slice (stackRegion c.cpu) 240 32 := by
  unfold Crypto.Ed25519.FeMul.X86_64.rightAddr
  rw [tail.calledView.right]
  have address := localSlice c.cpu 240 32
  change fieldRegion ((multiplyStage x).right s) = _
  cases x <;> simpa [multiplyStage, FieldStage.right, tail.stack, fieldRegion] using
    (address.resolve_right (by decide)).symm

theorem multiplyOutput {base : Val} {c : Invocation base} {s : Cpu} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    fieldRegion (mulOutput ((multiplyStage x).called s)) = slice (stackRegion c.cpu) (looseOffset x) 32 := by
  have addr := localSlice c.cpu (looseOffset x) 32
  cases x
  · unfold Crypto.Ed25519.FeMul.X86_64.resultAddr multiplyStage at *
    rw [tail.calledView.destinationY rfl, tail.stack]
    exact (addr.resolve_right (by decide)).symm
  · unfold Crypto.Ed25519.FeMul.X86_64.resultAddr multiplyStage at *
    rw [tail.calledView.destinationX rfl, tail.stack]
    exact (addr.resolve_right (by decide)).symm

theorem freezeSource {base : Val} {c : Invocation base} {s : Cpu} (x : Bool)
    (tail : FieldTail c (freezeStage x) s) :
    fieldRegion (freezeInput ((freezeStage x).called s)) = slice (stackRegion c.cpu) (looseOffset x) 32 := by
  unfold Crypto.Ed25519.Freeze.X86_64.inputAddr
  rw [tail.calledView.left]
  have addr := localSlice c.cpu (looseOffset x) 32
  cases x <;> simpa [freezeStage, FieldStage.left, tail.stack, looseOffset, fieldRegion] using
    (addr.resolve_right (by decide)).symm

theorem freezeDestination {base : Val} {c : Invocation base} {s : Cpu} (x : Bool)
    (tail : FieldTail c (freezeStage x) s) :
    fieldRegion (freezeOutput ((freezeStage x).called s)) = slice (stackRegion c.cpu) (canonicalOffset x) 32 := by
  unfold Crypto.Ed25519.Freeze.X86_64.resultAddr
  rw [tail.calledView.right]
  have addr := localSlice c.cpu (canonicalOffset x) 32
  cases x <;> simpa [freezeStage, FieldStage.right, tail.stack, canonicalOffset, fieldRegion] using
    (addr.resolve_right (by decide)).symm

theorem stackBaseAligned {base : Val} (c : Invocation base) (aligned : PowerAlignment c) :
    (stackRegion c.cpu).base.toNat % 8 = 0 := by
  change (c.cpu.regs.get .rsp - 392#64).toNat % 8 = 0
  rw [BitVec.toNat_sub_of_le (show 392#64 ≤ c.cpu.regs.get .rsp from c.stackFits)]
  have root := aligned.stack
  change ((c.cpu.regs.get .rsp).toNat - 392) % 8 = 0
  omega

theorem FieldTail.callAligned {base : Val} {c : Invocation base} {stage : FieldStage} {s : Cpu}
    (aligned : PowerAlignment c) (tail : FieldTail c stage s) :
    ((stage.called s).regs.get .rsp).toNat % 16 = 8 := by
  rw [tail.callStack, BitVec.toNat_sub_of_le (show 160#64 ≤ c.cpu.regs.get .rsp from by
    have := c.stackFits
    change 160 ≤ (c.cpu.regs.get .rsp).toNat
    omega)]
  have root := aligned.stack
  have fit := c.stackFits
  change ((c.cpu.regs.get .rsp).toNat - 160) % 16 = 8
  omega

theorem stackSliceAligned {base : Val} (c : Invocation base) (aligned : PowerAlignment c)
    (off n : Nat) (offAligned : (BitVec.ofNat 64 off).toNat % 8 = 0) :
    (slice (stackRegion c.cpu) off n).base.toNat % 8 = 0 :=
  alignedOffset _ _ (stackBaseAligned c aligned) offAligned

theorem stackSliceValid {base : Val} (c : Invocation base) {off n : Nat}
    (fits : off + n ≤ 392) (positive : 0 < n) : (slice (stackRegion c.cpu) off n).Valid :=
  slice_valid c.stackValid fits positive

theorem stackSliceInside {base : Val} (c : Invocation base) {off n : Nat}
    (fits : off + n ≤ 392) (positive : 0 < n) (p : Val)
    (inside : (slice (stackRegion c.cpu) off n).Contains p) : (stackRegion c.cpu).Contains p :=
  slice_inside c.stackValid fits positive p inside

theorem codeRegionAccess {base : Val} {auth : Authority} {image : List (Array UInt8)}
    (code : CodeAuthority image base auth) {p : Val}
    (inside : (⟨base, byteLength image⟩ : Region).Contains p) :
    canonical p = true ∧ auth.executable p := by
  let i := p.toNat - base.toNat
  have span : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + byteLength image := inside
  have within : i < byteLength image := by dsimp [i]; omega
  have address : p = base + BitVec.ofNat 64 i := by
    exact (address_reconstruct _ _).symm.trans (by
      rw [BitVec.toNat_sub_of_le (show base ≤ p from span.1)])
  rw [address]
  exact code.code i within

end Crypto.Ed25519.PointEncode.X86_64
