import Proofs.Ed25519PointEncode.RISCV64FieldTail

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PointEncode.ARM64 (slice)
open Crypto.X25519.Add (fieldRegion)
open Crypto.ARM64.Imported (address_reconstruct)

theorem areaAccess {s : CPU} {region : Region} (area : ByteArea s region.base region.bytes) (p : Addr)
    (inside : region.Contains p) : s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
  let i := p.toNat - region.base.toNat
  have extent : region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + region.bytes := inside
  have valid : i < region.bytes := by dsimp [i]; omega
  have address : p = region.base + BitVec.ofNat 64 i :=
    (address_reconstruct _ _).symm.trans (by
      rw [BitVec.toNat_sub_of_le (show region.base ≤ p from extent.1)])
  rw [address]
  exact ⟨area.read i valid, area.write i valid⟩

local notation "mulLeft" => Crypto.Ed25519.FeMul.RISCV64.leftAddr
local notation "mulRight" => Crypto.Ed25519.FeMul.RISCV64.rightAddr
local notation "mulOutput" => Crypto.Ed25519.FeMul.RISCV64.resultAddr
local notation "mulScratch" => Crypto.Ed25519.FeMul.RISCV64.scratchRegion
local notation "freezeInput" => Crypto.Ed25519.Freeze.RISCV64.Standard.inputAddr
local notation "freezeOutput" => Crypto.Ed25519.Freeze.RISCV64.Standard.resultAddr

theorem multiplyScratch {base : Addr} {c : Invocation base} {s : CPU} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    mulScratch (execute (multiplyStage x).code s) = slice (stackRegion c.cpu) 208 64 := by
  unfold Crypto.Ed25519.FeMul.RISCV64.scratchRegion Crypto.X25519.Mul.RISCV64.stackBase
  rw [show (execute (multiplyStage x).code s).reg 2 = s.reg 2#5 from ((multiplyStage x).argumentEffect s).stack, tail.stack]
  unfold slice stackRegion
  congr 1
  change c.cpu.reg 2#5 - 208#64 - 64#64 = c.cpu.reg 2#5 - 480#64 + 208#64
  bv_omega

theorem multiplyLeft {base : Addr} {c : Invocation base} {s : CPU} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    fieldRegion (mulLeft (execute (multiplyStage x).code s)) = slice (inputRegion c.cpu) (pointOffset x) 32 := by
  unfold Crypto.Ed25519.FeMul.RISCV64.leftAddr
  rw [((multiplyStage x).argumentEffect s).left]
  cases x <;> simp [multiplyStage, FieldStage.left, tail.point, pointOffset, slice, fieldRegion]

theorem multiplyRight {base : Addr} {c : Invocation base} {s : CPU} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    fieldRegion (mulRight (execute (multiplyStage x).code s)) = slice (stackRegion c.cpu) 272 32 := by
  unfold Crypto.Ed25519.FeMul.RISCV64.rightAddr
  rw [((multiplyStage x).argumentEffect s).right, stackOffset _ _ _ (by decide)]
  cases x <;> simp [multiplyStage, FieldStage.right, tail.stack, fieldRegion]

theorem multiplyOutput {base : Addr} {c : Invocation base} {s : CPU} (x : Bool)
    (tail : FieldTail c (multiplyStage x) s) :
    fieldRegion (mulOutput (execute (multiplyStage x).code s)) = slice (stackRegion c.cpu) (looseOffset x) 32 := by
  unfold Crypto.Ed25519.FeMul.RISCV64.resultAddr
  rw [stackOffset _ _ _ (by cases x <;> decide)]
  cases x
  · rw [((multiplyStage false).argumentEffect s).destinationY rfl, tail.stack]
    rfl
  · rw [((multiplyStage true).argumentEffect s).destinationX rfl, tail.stack]
    rfl

theorem freezeSource {base : Addr} {c : Invocation base} {s : CPU} (x : Bool)
    (tail : FieldTail c (freezeStage x) s) :
    fieldRegion (freezeInput (execute (freezeStage x).code s)) = slice (stackRegion c.cpu) (looseOffset x) 32 := by
  unfold Crypto.Ed25519.Freeze.RISCV64.Standard.inputAddr
  rw [((freezeStage x).argumentEffect s).left, stackOffset _ _ _ (by cases x <;> decide)]
  cases x <;> simp [freezeStage, FieldStage.left, tail.stack, looseOffset, fieldRegion]

theorem freezeDestination {base : Addr} {c : Invocation base} {s : CPU} (x : Bool)
    (tail : FieldTail c (freezeStage x) s) :
    fieldRegion (freezeOutput (execute (freezeStage x).code s)) = slice (stackRegion c.cpu) (canonicalOffset x) 32 := by
  unfold Crypto.Ed25519.Freeze.RISCV64.Standard.resultAddr
  rw [((freezeStage x).argumentEffect s).right, stackOffset _ _ _ (by cases x <;> decide)]
  cases x <;> simp [freezeStage, FieldStage.right, tail.stack, canonicalOffset, fieldRegion]

end Crypto.Ed25519.PointEncode.RISCV64
