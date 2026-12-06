import Proofs.Ed25519PublicKey.X86CallerPublicPointResult
import Proofs.Ed25519PublicKey.X86LinkedFetch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.X25519.Mul.X86_64 (SpanOutside)

theorem x86StackLength (windows : Bool) (s : Cpu) :
    (stackAllocation (x86Profile windows) (s.regs.get .rsp)).bytes = 1416 := by cases windows <;> rfl

theorem x86StackFloor (windows : Bool) (s : Cpu) :
    (stackAllocation (x86Profile windows) (s.regs.get .rsp)).base = rootPointStackFloor s := by cases windows <;> rfl

theorem x86LiteralReadonly {windows base auth} {s : Cpu}
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (pool : LinkedLiteral) (j : Nat) (fit : j < (literalRegion (x86Profile windows) base pool).bytes) :
    ¬ auth.writable ((literalRegion (x86Profile windows) base pool).base + BitVec.ofNat 64 j) := by
  let p := (literalRegion (x86Profile windows) base pool).base + BitVec.ofNat 64 j
  have held : (publicKeyScope windows base s).shared p := Or.inr (Or.inl
    ⟨pool, caller_region_contains_offset _ (geometry.literalExtent pool) j fit⟩)
  exact fun w => geometry.separates p held (rights.write p w)

private theorem coefficientAddress (windows : Bool) (base : Val) :
    imageBase windows base .pointAdd + 3856#64 = base + 7120#64 := by
  cases windows <;> simp only [imageBase, x86Profile, routineExtent, BitVec.add_assoc] <;> rfl

private theorem coefficientRegion (windows : Bool) (base : Val) :
    literalRegion (x86Profile windows) base .twiceCoefficient = ⟨base + 7120#64, 32⟩ := by cases windows <;> rfl

private theorem basePointRegion (windows : Bool) (base : Val) :
    literalRegion (x86Profile windows) base .basePoint = ⟨base + 7352#64, 128⟩ := by cases windows <;> rfl

private theorem coefficientAway {windows base} {s : Cpu}
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (j off bytes : Nat) (source : j < 32) (fits : off + bytes ≤ 1416) :
    bytes ≤ (base + 7120#64 + BitVec.ofNat 64 j - (rootPointStackFloor s + BitVec.ofNat 64 off)).toNat := by
  let p := base + 7120#64 + BitVec.ofNat 64 j
  let slot := rootPointStackFloor s + BitVec.ofNat 64 off
  let delta := (p - slot).toNat
  change bytes ≤ delta
  by_contra! close
  have agree : (stackAllocation (x86Profile windows) (s.regs.get .rsp)).base + BitVec.ofNat 64 (off + delta) = p := by
    rw [x86StackFloor, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact address_reconstruct slot p
  have inside : (stackAllocation (x86Profile windows) (s.regs.get .rsp)).Contains p := by
    rw [← agree]
    exact caller_region_contains_offset _ geometry.stackValid _ (by rw [x86StackLength]; omega)
  have literal : (literalRegion (x86Profile windows) base .twiceCoefficient).Contains p := by
    have shape := coefficientRegion windows base
    have valid : (Region.mk (base + 7120#64) 32).Valid := shape ▸ geometry.literalExtent .twiceCoefficient
    rw [shape]
    exact caller_region_contains_offset _ valid j source
  exact geometry.literalStack .twiceCoefficient p ⟨literal, inside⟩

structure RootPointResources (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  images : CallerRoundImages windows base auth s
  read : FieldReadBytes auth (rootPointStackFloor s) 1416
  write : FieldWriteBytes auth (rootPointStackFloor s) 1416
  tableRead : FieldReadBytes auth (base + 7352#64) 128
  tableImage : BasePointLoaded s (base + 7352#64)
  coefficientRead : FieldReadBytes auth (base + 7120#64) 32
  coefficientImage : fieldAt s (base + 7120#64) = linkedTwiceCoefficient

theorem rootPointMemory_fromGeometry {windows base auth s}
    (data : RootPointResources windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    PublicPointMemory windows base auth s := by
  refine ⟨data.images, data.read, data.write, data.tableRead, data.coefficientRead, ?_, ?_⟩
  · intro i j
    have away := coefficientAway geometry (8 * i.val + j.val) 0 64 (by have := i.isLt; have := j.isLt; omega) (by decide)
    simpa only [BitVec.add_zero] using away
  · intro j
    exact coefficientAway geometry j.val 72 8 j.isLt (by decide)

theorem rootPointLiterals_fromGeometry {windows base auth s}
    (data : RootPointResources windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth) :
    PublicPointLiterals windows base auth s := by
  have table : ∀ j < 128, ¬ auth.writable (base + 7352#64 + BitVec.ofNat 64 j) := by
    intro j fit
    have accepted : j < (literalRegion (x86Profile windows) base .basePoint).bytes := by
      rw [basePointRegion]
      exact fit
    have held := x86LiteralReadonly geometry rights .basePoint j accepted
    rwa [basePointRegion] at held
  have coefficient : PointCoefficientLiteral auth (base + 7120#64) s := by
    refine ⟨data.coefficientImage, ?_⟩
    intro j
    have accepted : j.val < (literalRegion (x86Profile windows) base .twiceCoefficient).bytes := by
      rw [coefficientRegion]
      exact j.isLt
    have held := x86LiteralReadonly geometry rights .twiceCoefficient j.val accepted
    rwa [coefficientRegion] at held
  exact ⟨data.tableImage, table, (coefficientAddress windows base).symm ▸ coefficient⟩

end Crypto.Ed25519.PublicKey.X86_64
