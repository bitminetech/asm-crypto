import Proofs.BlsG1Compress.ARMLinked
import Proofs.BlsG1Affine.ARMContext

namespace Crypto.BlsG1Compress.ARM64

set_option maxRecDepth 20000

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

open Crypto.BlsG1Affine.ARM64 (constantMember)

def Image.area (base : Address) : Image → Region
  | .wrapper => ⟨base, 188⟩
  | .affine i => Crypto.BlsG1Affine.ARM64.codeArea (Callee.affine.base base) i
  | .toBytes .wrapper => Crypto.BlsFpToBytes.ARM64.StandardCall.codeRegion (Callee.toBytes.base base)
  | .toBytes .canonical => Crypto.BlsFpToBytes.ARM64.StandardCall.canonicalRegion (Callee.toBytes.base base)
  | .toBytes .multiply => Crypto.BlsFpToBytes.ARM64.StandardCall.multiplyRegion (Callee.toBytes.base base)
  | .signBit .wrapper => Crypto.BlsFpSignBit.ARM64.StandardCall.codeRegion (Callee.signBit.base base)
  | .signBit .canonical => Crypto.BlsFpSignBit.ARM64.StandardCall.canonicalRegion (Callee.signBit.base base)
  | .signBit .multiply => Crypto.BlsFpSignBit.ARM64.StandardCall.multiplyRegion (Callee.signBit.base base)

def codeMember (base p : Address) : Prop := ∃ i, (Image.area base i).Contains p

def signLiteral (base : Address) : Region :=
  Crypto.BlsFpSignBit.ARM64.StandardCall.constantsRegion (Callee.signBit.base base)

def poolMember (base p : Address) : Prop :=
  constantMember (Callee.affine.base base) p ∨
  (Crypto.BlsFpToBytes.ARM64.StandardCall.constantsRegion (Callee.toBytes.base base)).Contains p ∨
  (signLiteral base).Contains p

def input (s : State) : Region := ⟨s.readReg64 .x0, 144⟩
def output (s : State) : Region := ⟨s.readReg64 .x1, 48⟩
def frame (s : State) : Region := stackRegion s.sp 1488

def scope (base : Address) (s : State) : BorrowScope where
  shared p := codeMember base p ∨ poolMember base p ∨ (input s).Contains p
  exclusive p := (output s).Contains p ∨ (frame s).Contains p

def point (s : State) : Crypto.BlsG1Neg.Point :=
  let x := (input s).base
  ⟨(readWords s.mem x).bytes, (readWords s.mem (x + 48#64)).bytes, (readWords s.mem (x + 96#64)).bytes⟩

def inverseAddress (base : Address) : Address :=
  Crypto.BlsG1Affine.ARM64.inverseBase (Callee.affine.base base)

def exponentArea (base : Address) : Region := Crypto.BlsFpInverse.ARM64.Standard.exponentArea (inverseAddress base)
def oneArea (base : Address) : Region := Crypto.BlsFpInverse.ARM64.Standard.oneArea (inverseAddress base)
def modulusArea (base : Address) : Region := Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAddress base)

structure AffineConstants (base : Address) (s : State) : Prop where
  exponentValid : (exponentArea base).Valid
  exponentAligned : (exponentArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  modulusValid : (modulusArea base).Valid
  modulusAligned : (modulusArea base).base.toNat % 8 = 0
  exponentValue : (readWords s.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  oneValue : (readWords s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  modulusValue : readWords s.mem (modulusArea base).base = Crypto.BlsFpNeg.modulusWords
  inverseValue : s.mem.read64 ((modulusArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Caller (base : Address) where
  cpu : State
  atEntry : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (input cpu).base.toNat % 8 = 0
  alignedOutput : (output cpu).base.toNat % 8 = 0
  stackAvailable : 1488 ≤ cpu.sp.toNat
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
  canonical : Crypto.BlsG1Neg.Valid (point cpu)
  affineConstants : AffineConstants base cpu
  signLiteralValid : (signLiteral base).Valid
  signLiteralAligned : (signLiteral base).base.toNat % 8 = 0
  signModulus : readWords cpu.mem (signLiteral base).base = Crypto.BlsFpNeg.modulusWords
  signInverse : cpu.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Invocation (base : Address) extends Caller base where
  permissions : ScopedPermissions (scope base cpu) cpu.mem

structure Cursor (base : Address) (origin current : State) (offset : Nat) : Prop where
  pc : current.pc = base + BitVec.ofNat 64 offset
  stack : current.sp = origin.sp - 208#64
  live : current.status = .Running
  input : current.readReg64 .x20 = (input origin).base
  output : current.readReg64 .x19 = (output origin).base

theorem frame_valid {base : Address} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

def affineArea (s : State) : Region := regionSlice (frame s) 1280 96

def affineX (s : State) : Region := regionSlice (frame s) 1280 48

def affineY (s : State) : Region := regionSlice (frame s) 1328 48

def signArea (s : State) : Region := regionSlice (frame s) 1376 8

def savedArea (s : State) : Region := regionSlice (frame s) 1392 96

theorem affine_area_eq (s : State) : affineArea s = ⟨s.sp - 208#64, 96⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_x_eq (s : State) : affineX s = ⟨s.sp - 208#64, 48⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

theorem affine_y_eq (s : State) : affineY s = ⟨s.sp - 208#64 + 48#64, 48⟩ := by
  unfold affineY
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem sign_area_eq (s : State) : signArea s = ⟨s.sp - 208#64 + 96#64, 8⟩ := by
  unfold signArea
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  bv_omega

theorem saved_area_eq (s : State) : savedArea s = ⟨s.sp - 96#64, 96⟩ :=
  stackRegion_slice _ _ _ _ (by decide)

def childStack (s : State) (n : Nat) : Region := stackRegion s.sp n

theorem child_stack_eq {base : Address} {origin current : State} {offset : Nat}
    (cursor : Cursor base origin current offset) (n : Nat) (fits : n ≤ 1280) :
    childStack current n = regionSlice (frame origin) (1280 - n) n := by
  unfold childStack frame
  rw [stackRegion_slice _ _ _ _ (by omega), stackRegion, cursor.stack, BitVec.sub_sub]
  have length : 1488 - (1280 - n) = 208 + n := by omega
  rw [length, BitVec.ofNat_add]

theorem child_stack_inside {base : Address} (c : Invocation base) {current : State} {offset : Nat}
    (cursor : Cursor base c.cpu current offset) (n : Nat) (fits : n ≤ 1280) :
    ∀ p, (childStack current n).Contains p → (frame c.cpu).Contains p := by
  rw [child_stack_eq cursor n fits]
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1280 - n + n ≤ 1488; omega)

theorem child_stack_disjoint {base : Address} (c : Invocation base) {current : State} {offset : Nat}
    (cursor : Cursor base c.cpu current offset) (n off bytes : Nat)
    (fits : n ≤ 1280) (localStart : 1280 ≤ off) (localEnd : off + bytes ≤ 1488) :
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

end Crypto.BlsG1Compress.ARM64
