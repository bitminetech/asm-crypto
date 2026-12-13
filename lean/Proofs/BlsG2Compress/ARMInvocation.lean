import Proofs.BlsG2Compress.ARMLinked
import Proofs.BlsG2Affine.ARMInvocation
import Proofs.BlsFp2Inverse.ARMStage
import Proofs.BlsFp2SignBit.ARMStandardResources

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

open Crypto.BlsG2Affine.ARM64 (constantMember)

def Image.area (base : Address) : Image → Region
  | .wrapper => ⟨base, 236⟩
  | .affine i => Crypto.BlsG2Affine.ARM64.codeArea (Callee.affine.base base) i
  | .toBytes .wrapper => Crypto.BlsFpToBytes.ARM64.StandardCall.codeRegion (Callee.toHigh.base base)
  | .toBytes .canonical => Crypto.BlsFpToBytes.ARM64.StandardCall.canonicalRegion (Callee.toHigh.base base)
  | .toBytes .multiply => Crypto.BlsFpToBytes.ARM64.StandardCall.multiplyRegion (Callee.toHigh.base base)
  | .signBit .wrapper => Crypto.BlsFp2SignBit.ARM64.StandardCall.codeRegion (Callee.signBit.base base)
  | .signBit (.sign .wrapper) => Crypto.BlsFpSignBit.ARM64.StandardCall.codeRegion
      (Crypto.BlsFp2SignBit.ARM64.StandardCall.signBase (Callee.signBit.base base))
  | .signBit (.sign .canonical) => Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalRegion
      (Crypto.BlsFp2SignBit.ARM64.StandardCall.signBase (Callee.signBit.base base))
  | .signBit (.sign .multiply) => Crypto.BlsFpSignBit.ARM64.StandardCall.multiplyRegion
      (Crypto.BlsFp2SignBit.ARM64.StandardCall.signBase (Callee.signBit.base base))

def codeMember (base p : Address) : Prop := ∃ i, (Image.area base i).Contains p

def signConstantArea (base : Address) : Region :=
  Crypto.BlsFp2SignBit.ARM64.StandardCall.constantPool (Callee.signBit.base base)

def poolMember (base p : Address) : Prop :=
  constantMember (Callee.affine.base base) p ∨
  (Crypto.BlsFpToBytes.ARM64.StandardCall.constantsRegion (Callee.toHigh.base base)).Contains p ∨
  (Crypto.BlsFp2SignBit.ARM64.StandardCall.childPool (Callee.signBit.base base)).Contains p ∨
  (signConstantArea base).Contains p

def input (s : State) : Region := ⟨s.readReg64 .x0, 288⟩
def output (s : State) : Region := ⟨s.readReg64 .x1, 96⟩
def frame (s : State) : Region := stackRegion s.sp 1856

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ poolMember base p ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

def point (s : State) : Crypto.BlsG2Neg.Point :=
  let projective := (Crypto.BlsFp6Neg.readFp6 s.mem (input s).base).bytes
  ⟨projective.c0, projective.c1, projective.c2⟩

def inverseAddress (base : Address) : Address :=
  Crypto.BlsFp2Inverse.ARM64.inverseAt
    (Crypto.BlsG2Affine.ARM64.inverseBase (Callee.affine.base base))

def exponentArea (base : Address) : Region := Crypto.BlsFpInverse.ARM64.Standard.exponentArea (inverseAddress base)
def oneArea (base : Address) : Region := Crypto.BlsFpInverse.ARM64.Standard.oneArea (inverseAddress base)
def modulusArea (base : Address) : Region := Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAddress base)

def squaredArea (base : Address) : Region := Crypto.BlsG2Affine.ARM64.mulConstants (Callee.affine.base base)

structure AffineConstants (base : Address) (s : State) : Prop where
  squaredValid : (squaredArea base).Valid
  squaredValue : Crypto.Kzg.FrMul.pack
    (Crypto.BlsFp2Mul.ARM64.readWords s.mem (squaredArea base).base 12) = Crypto.BlsFpNeg.modulus * Crypto.BlsFpNeg.modulus
  exponentValid : (exponentArea base).Valid
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  modulusValid : (modulusArea base).Valid
  modulusAligned : (modulusArea base).base.toNat % 8 = 0
  exponentValue : (readWords s.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords s.mem (modulusArea base).base = Crypto.BlsFpNeg.modulusWords
  inverseValue : s.mem.read64 ((modulusArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  mulPoolValid : (Crypto.BlsG2Affine.ARM64.mulPool (Callee.affine.base base)).Valid
  inverseAddValid : (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (Callee.affine.base base))).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (Callee.affine.base base))).Valid
  squarePoolValid : ∀ op, (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (Callee.affine.base base)) op).Valid
  mulPoolValue : readWords s.mem (Crypto.BlsG2Affine.ARM64.mulPool (Callee.affine.base base)).base =
    Crypto.BlsFpNeg.modulusWords
  mulPoolInverse : s.mem.read64 ((Crypto.BlsG2Affine.ARM64.mulPool
    (Callee.affine.base base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.addConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (Callee.affine.base base))).base = Crypto.BlsFpNeg.modulusWords
  inverseNegateValue : readWords s.mem (Crypto.BlsFp2Inverse.ARM64.negateConstants
    (Crypto.BlsG2Affine.ARM64.inverseBase (Callee.affine.base base))).base = Crypto.BlsFpNeg.modulusWords
  squarePoolValue : ∀ op, readWords s.mem (Crypto.BlsFp2SquareStandard.ARM64.constants
    (Crypto.BlsG2Affine.ARM64.squareBase (Callee.affine.base base)) op).base = Crypto.BlsFpNeg.modulusWords
  signPoolValid : (signConstantArea base).Valid
  signPoolAligned : (signConstantArea base).base.toNat % 8 = 0
  signPoolValue : readWords s.mem (signConstantArea base).base = Crypto.BlsFpNeg.modulusWords
  signPoolInverse : s.mem.read64 ((signConstantArea base).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Caller (base : Address) where
  cpu : State
  atEntry : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (input cpu).base.toNat % 8 = 0
  alignedOutput : (output cpu).base.toNat % 8 = 0
  stackAvailable : 1856 ≤ cpu.sp.toNat
  validInput : (input cpu).Valid
  validOutput : (output cpu).Valid
  validCode : ∀ i, (Image.area base i).Valid
  apart : (input cpu).Disjoint (output cpu)
  stackInput : (input cpu).Disjoint (frame cpu)
  stackOutput : (output cpu).Disjoint (frame cpu)
  noCodeWrite : ∀ p, (scope base cpu).exclusive p → ¬codeMember base p
  noConstantWrite : ∀ p, (scope base cpu).exclusive p → ¬poolMember base p
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  readOutput : ∀ p, (output cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readConstants : ∀ p, poolMember base p → cpu.mem.canRead p 1 = true
  canonical : Crypto.BlsG2Neg.Valid (point cpu)
  affineConstants : AffineConstants base cpu

structure Invocation (base : Address) extends Caller base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure Cursor (base : Address) (origin current : State) (offset : Nat) : Prop where
  pc : current.pc = base + BitVec.ofNat 64 offset
  stack : current.sp = origin.sp - 304#64
  live : current.status = .Running
  input : current.readReg64 .x19 = (input origin).base
  output : current.readReg64 .x20 = (output origin).base

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

def affineArea (s : State) : Region := regionSlice (frame s) 1552 192

def affineLow (s : State) : Region := regionSlice (frame s) 1552 48
def affineHigh (s : State) : Region := regionSlice (frame s) 1600 48

def affineY (s : State) : Region := regionSlice (frame s) 1648 96

def signArea (s : State) : Region := regionSlice (frame s) 1744 8

def savedArea (s : State) : Region := regionSlice (frame s) 1760 96

theorem affine_area_eq (s : State) : affineArea s = ⟨s.sp - 304#64, 192⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_low_eq (s : State) : affineLow s = ⟨s.sp - 304#64, 48⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_high_eq (s : State) : affineHigh s = ⟨s.sp - 304#64 + 48#64, 48⟩ := by
  unfold affineHigh
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem affine_y_eq (s : State) : affineY s = ⟨s.sp - 304#64 + 96#64, 96⟩ := by
  unfold affineY
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem sign_area_eq (s : State) : signArea s = ⟨s.sp - 304#64 + 192#64, 8⟩ := by
  unfold signArea
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem saved_area_eq (s : State) : savedArea s = ⟨s.sp - 96#64, 96⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

def childStack (s : State) (n : Nat) : Region := stackRegion s.sp n

theorem child_stack_eq {base : Address} {origin current : State} {offset : Nat}
    (cursor : Cursor base origin current offset) (n : Nat) (fits : n ≤ 1552) :
    childStack current n = regionSlice (frame origin) (1552 - n) n := by
  unfold childStack frame
  rw [stackRegion_slice _ _ _ _ (by omega), stackRegion, cursor.stack, BitVec.sub_sub]
  have length : 1856 - (1552 - n) = 304 + n := by omega
  rw [length, BitVec.ofNat_add]

theorem child_stack_inside {base : Address} (c : Invocation base) {current : State} {offset : Nat}
    (cursor : Cursor base c.cpu current offset) (n : Nat) (fits : n ≤ 1552) :
    ∀ p, (childStack current n).Contains p → (frame c.cpu).Contains p := by
  rw [child_stack_eq cursor n fits]
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1552 - n + n ≤ 1856; omega)

theorem child_stack_disjoint {base : Address} (c : Invocation base) {current : State} {offset : Nat}
    (cursor : Cursor base c.cpu current offset) (n off bytes : Nat)
    (fits : n ≤ 1552) (localStart : 1552 ≤ off) (localEnd : off + bytes ≤ 1856) :
    (childStack current n).Disjoint (regionSlice (frame c.cpu) off bytes) := by
  rw [child_stack_eq cursor n fits]
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by omega) localEnd

structure Context (base : Address) (origin current : State) : Prop where
  loaded : ∀ i, (imageAt base i).CodeLoaded current.mem
  read : ∀ p, origin.mem.canRead p 1 = true → current.mem.canRead p 1 = true
  write : ∀ p, origin.mem.canWrite p 1 = true → current.mem.canWrite p 1 = true
  inputs : ∀ p, (input origin).Contains p → current.mem.cells p = origin.mem.cells p
  literals : ∀ p, poolMember base p → current.mem.cells p = origin.mem.cells p

theorem initial_context {base : Address} (c : Invocation base) : Context base c.cpu c.cpu :=
  ⟨c.loaded, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Context.advance {base : Address} {origin s t : State} {events}
    (ctx : Context base origin s) (walk : LinkedExecution (imageAt base) s events t)
    (keptInput : ∀ p, (input origin).Contains p → t.mem.cells p = s.mem.cells p)
    (keptPool : ∀ p, poolMember base p → t.mem.cells p = s.mem.cells p) : Context base origin t :=
  ⟨fun i => walk.keeps_code (ctx.loaded i),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_read walk p 1 (ctx.read p allowed),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_write walk p 1 (ctx.write p allowed),
    fun p held => (keptInput p held).trans (ctx.inputs p held),
    fun p held => (keptPool p held).trans (ctx.literals p held)⟩

end Crypto.BlsG2Compress.ARM64
