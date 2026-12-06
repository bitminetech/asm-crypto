import Proofs.Ed25519PublicKey.RISCV64CallerAddRound
import Proofs.Ed25519PublicKey.RISCV64CallerSelect
import Proofs.Ed25519PublicKey.RISCV64CallerLatch
import Proofs.Ed25519PublicKey.RISCV64PointFrameGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey (linkedTwiceCoefficient)

structure PointRoundMemory (base sp scalar : Addr) (s : CPU) : Prop where
  text : CallerText pointMulInstructions base 386 s
  aligned : base.toNat % 2 = 0
  doubleCode : PointFieldLinkage .doubling (base + 896#64) s
  addCode : PointFieldLinkage .addition (base + 384#64) s
  doubleFrame : PointByteArea s (sp - 560#64) 560
  addFrame : PointByteArea s (sp - 752#64) 752
  work : PointByteArea s sp 384
  scalarRAM : RAMWindow scalar 32
  scalarRead : ∀ i < 32, s.mem.canRead (scalar + BitVec.ofNat 64 i) 1 = true
  coefficient : PointCoefficientRead s (base + 3464#64)
  coefficientValue : fieldAt s (base + 3464#64) = linkedTwiceCoefficient
  coefficientStable : ∀ j : Fin 32,
    let p := base + 3464#64 + BitVec.ofNat 64 j.val
    ((s.mem.perm p).w && !(s.mem.perm p).x) = false
  literalFrame : ∀ j : Fin 32, 752 ≤
    (base + 3464#64 + BitVec.ofNat 64 j.val - (sp - 752#64)).toNat
  literalOutput : ∀ j : Fin 32, 128 ≤
    (base + 3464#64 + BitVec.ofNat 64 j.val - (sp + 128#64)).toNat

theorem PointFieldLinkage.native {op : PointOperation} {base : Addr} {s t : CPU} {P events}
    (code : PointFieldLinkage op base s) (trace : BorrowedSailTrace P s events t) :
    PointFieldLinkage op base t :=
  ⟨code.core.native trace, fun which => (code.field which).native trace⟩

theorem PointRoundMemory.follow {base sp scalar : Addr} {s t : CPU} {P}
    (input : PointRoundMemory base sp scalar s) (phase : BorrowedPhase P s t) :
    PointRoundMemory base sp scalar t := by
  obtain ⟨_, trace⟩ := phase
  have rd (p : Addr) (n : Nat) := trace.keepsRead p n
  have same : fieldAt t (base + 3464#64) = fieldAt s (base + 3464#64) := by
    apply fieldAt_agrees
    intro j
    exact trace.keepsUnwritable _ (input.coefficientStable j)
  refine ⟨input.text.native trace, input.aligned, input.doubleCode.native trace, input.addCode.native trace,
    input.doubleFrame.copy trace.permissions rd, input.addFrame.copy trace.permissions rd,
    input.work.copy trace.permissions rd, input.scalarRAM, (fun j fit => rd _ _ (input.scalarRead j fit)),
    input.coefficient.copy (rd _ _), same.trans input.coefficientValue, ?_, input.literalFrame, input.literalOutput⟩
  intro j
  dsimp only
  rw [trace.permissions]
  exact input.coefficientStable j

theorem PointRoundMemory.double {base sp scalar : Addr} {s : CPU}
    (input : PointRoundMemory base sp scalar s)
    (pc : s.pc = base + 172#64) (stack : s.reg 2#5 = sp) : DoubleRoundMemory base s := by
  have area := input.work.slice 0 128 (by decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at area
  exact ⟨input.text, pc, input.aligned, input.doubleCode, stack.symm ▸ input.doubleFrame, stack.symm ▸ area⟩

theorem PointRoundMemory.add {base sp scalar : Addr} {s : CPU}
    (input : PointRoundMemory base sp scalar s)
    (pc : s.pc = base + 180#64) (stack : s.reg 2#5 = sp) : AddRoundMemory base s := by
  have a := input.work.slice 0 128 (by decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at a
  exact ⟨input.text, pc, input.aligned, input.addCode, stack.symm ▸ input.addFrame, stack.symm ▸ a,
    stack.symm ▸ input.work.slice 128 128 (by decide) (by decide) (by decide),
    stack.symm ▸ input.work.slice 256 128 (by decide) (by decide) (by decide),
    input.coefficient, input.coefficientValue, stack.symm ▸ input.literalFrame, stack.symm ▸ input.literalOutput⟩

private theorem scalarByteOffset (i : Fin 256) :
    let p := (BitVec.ofNat 64 i.val >>> 3)
    p = BitVec.ofNat 64 (i.val / 8) ∧ i.val / 8 < 32 := by
  revert i
  decide +kernel

theorem PointRoundMemory.mask {base sp scalar : Addr} {s : CPU}
    (input : PointRoundMemory base sp scalar s) (pc : s.pc = base + 190#64)
    (ptr : s.reg 9#5 = scalar) (i : Fin 256) (index : s.reg 18#5 = BitVec.ofNat 64 i.val) :
    PointMaskPlacement s := by
  apply pointMask_fromText input.text pc input.aligned
  have addr : (s.reg 18#5 >>> 3) + s.reg 9#5 = scalar + BitVec.ofNat 64 (i.val / 8) := by
    rw [index, ptr, (scalarByteOffset i).1, BitVec.add_comm]
  refine ⟨?_, ?_⟩
  · rw [addr]
    exact input.scalarRAM.offset (by have fit := (scalarByteOffset i).2; omega) (by decide)
  · rw [addr]
    exact input.scalarRead _ (scalarByteOffset i).2

theorem PointRoundMemory.select {base sp scalar : Addr} {s : CPU}
    (input : PointRoundMemory base sp scalar s) (pc : s.pc = base + 222#64)
    (cursor : s.reg 7#5 = sp) (bit : Bool) (mask : s.reg 6#5 = if bit then -1#64 else 0#64)
    (limit : s.reg 28#5 = s.reg 7#5 + 128#64) :
    PointSelectPlacement s := by
  have work := input.work.slice 0 256 (by decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← cursor] at work
  apply pointSelect_fromText input.text pc input.aligned work bit mask limit
  have bound := work.ram.noWrap
  omega

end Crypto.Ed25519.PublicKey.RISCV64
