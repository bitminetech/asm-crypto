import Proofs.Ed25519PointEncode.RISCV64TailReplay
import Proofs.Ed25519PointEncode.RISCV64PowerCaller
import Proofs.Ed25519FeMul.RISCV64Ambient
import Proofs.Ed25519Freeze.RISCV64Ambient

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText forwardEven)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.X25519.Add (fieldRegion)

def multiplyStage (x : Bool) : FieldStage := if x then .multiplyX else .multiplyY
def freezeStage (x : Bool) : FieldStage := if x then .freezeX else .freezeY
def pointOffset (x : Bool) : Nat := if x then 0 else 32
def looseOffset (x : Bool) : Nat := if x then 304 else 336
def canonicalOffset (x : Bool) : Nat := if x then 272 else 304

structure FieldTail {base : Addr} (c : Invocation base) (stage : FieldStage) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 stage.offset
  multiply : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base) 670 s
  freeze : CallerText Crypto.Ed25519.Freeze.riscvInstructions (freezeBase base) 186 s
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 208#64
  point : s.reg 9#5 = (inputRegion c.cpu).base
  destination : s.reg 8#5 = (outputRegion c.cpu).base
  localStack : ByteArea s (stackRegion c.cpu).base 480
  inputRead : ∀ p, (inputRegion c.cpu).Contains p → s.mem.canRead p 1 = true

theorem FieldTail.enterPC {base : Addr} {c : Invocation base} {stage : FieldStage} {s : CPU}
    (tail : FieldTail c stage s) :
    (execute stage.code s).pc = base + BitVec.ofNat 64 stage.target := by
  rw [(stage.argumentEffect s).pc, tail.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  cases stage <;> rfl

theorem FieldTail.enterLink {base : Addr} {c : Invocation base} {stage : FieldStage} {s : CPU}
    (tail : FieldTail c stage s) :
    (execute stage.code s).reg 1#5 = base + BitVec.ofNat 64 stage.resume := by
  rw [(stage.argumentEffect s).link, tail.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  cases stage <;> rfl

theorem FieldTail.enterAligned {base : Addr} {c : Invocation base} {stage : FieldStage} {s : CPU}
    (tail : FieldTail c stage s) : ((execute stage.code s).reg 2#5).toNat % 16 = 0 := by
  rw [(stage.argumentEffect s).stack, tail.stack, BitVec.toNat_sub_of_le (show 208#64 ≤ c.cpu.reg 2#5 from by
    have := c.stackFits
    change 208 ≤ (c.cpu.reg 2#5).toNat
    omega)]
  change ((c.cpu.reg 2#5).toNat - 208) % 16 = 0
  have fit := c.stackFits
  have aligned := c.stackAligned
  omega

theorem FieldTail.linkEven {base : Addr} {c : Invocation base} {stage : FieldStage} {s : CPU}
    (tail : FieldTail c stage s) : ((execute stage.code s).reg 1#5).toNat % 2 = 0 := by
  rw [tail.enterLink]
  exact forwardEven base _ c.even (by cases stage <;> decide)

theorem FieldTail.codeSurvives {base address : Addr} {c : Invocation base} {stage : FieldStage} {s : CPU}
    (_ : FieldTail c stage s) {image : List (Array UInt8)} {bytes : Nat}
    (text : CallerText image address bytes s) : CallerText image address bytes (execute stage.code s) := by
  have mem := (stage.argumentEffect s).memory
  exact ⟨by intro i hi; change UInt8.ofBitVec ((execute stage.code s).mem.read8 _) = _; rw [mem]; exact text.loaded i hi,
    text.ram, mem.symm ▸ text.exec, text.length⟩

set_option maxRecDepth 12000 in
theorem stackOffset (s : CPU) (off bytes : Nat) (bound : 272 ≤ off) :
    slice (stackRegion s) off bytes =
      ⟨s.reg 2#5 - 208#64 + BitVec.ofNat 64 (off - 272), bytes⟩ := by
  unfold slice stackRegion
  congr 1
  have same : BitVec.ofNat 64 off = 272#64 + BitVec.ofNat 64 (off - 272) := by
    rw [← show BitVec.ofNat 64 272 = 272#64 from rfl, ← BitVec.ofNat_add, Nat.add_sub_of_le bound]
  have localStack : s.reg 2#5 - 480#64 + 272#64 = s.reg 2#5 - 208#64 := by bv_omega
  rw [same, ← BitVec.add_assoc, localStack]

theorem FieldTail.stackSlice {base : Addr} {c : Invocation base} {stage : FieldStage} {s : CPU}
    (tail : FieldTail c stage s) {off bytes : Nat} (fits : off + bytes ≤ 480)
    (offAligned : off % 8 = 0) (positive : 0 < bytes) :
    ByteArea (execute stage.code s) (slice (stackRegion c.cpu) off bytes).base bytes := by
  have area := tail.localStack.slice off bytes fits offAligned positive
  exact ⟨area.ram, area.aligned, fun i hi => (stage.argumentEffect s).memory.symm ▸ area.read i hi,
    fun i hi => (stage.argumentEffect s).memory.symm ▸ area.write i hi⟩

end Crypto.Ed25519.PointEncode.RISCV64
