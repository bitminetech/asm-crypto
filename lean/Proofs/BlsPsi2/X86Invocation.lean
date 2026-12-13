import Proofs.BlsPsi2.X86Dispatch
import Proofs.BlsPsi2.Layout
import Proofs.BlsG2Affine.X86Invocation
import Proofs.BlsFp2MulFpStandard.X86Resources

namespace Crypto.BlsPsi2.X86_64

local instance featureProfileX86Invocation : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨false⟩

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def stackBytes : Nat := 1768
def pointArea (s : Cpu) : Region := stateArea (s.regs.get .rdi)
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) stackBytes
def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def affineFrame (s : Cpu) : Region := regionSlice (frame s) 0 1512
def callSlot (s : Cpu) : Region := regionSlice (frame s) 1512 8
def scratch (s : Cpu) : Region := regionSlice (frame s) 1520 192
def saved (s : Cpu) : Region := regionSlice (frame s) 1720 48

def scalarArea (base : Val) : Region := ⟨base+BitVec.ofInt 64 x86ScalarDelta,48⟩
def oneArea (base : Val) : Region := ⟨base+BitVec.ofInt 64 x86OneDelta,48⟩
def scalePool (base : Val) (_ : Cpu) : Region :=
  Crypto.BlsFp2MulFpStandard.X86_64.pool false (Child.scale.base base)
def negatePool (base : Val) (s : Cpu) : Region :=
  Crypto.BlsFp2NegStandard.X86_64.modulusTable (withCode s (Child.negate.base base))
def affineInverseBase (base : Val) (s : Cpu) : Val :=
  Crypto.BlsG2Affine.X86_64.inverseBase (withCode s (Child.affine.base base))
def affineMultiplyPool (base : Val) (s : Cpu) (op : Crypto.BlsFp2MulStandard.Operation) : Region :=
  Crypto.BlsG2Affine.X86_64.multiplyPool (withCode s (Child.affine.base base)) op

def affineSquarePool (base : Val) (s : Cpu) (op : Crypto.BlsFp2SquareStandard.Operation) : Region :=
  Crypto.BlsG2Affine.X86_64.squarePool (withCode s (Child.affine.base base)) op

def codeMember (base : Val) (s : Cpu) (p : Val) : Prop :=
  ∃ i : Image, (i.extent s base).Contains p

def constantMember (base : Val) (s : Cpu) (p : Val) : Prop :=
  (scalarArea base).Contains p ∨ (oneArea base).Contains p ∨
    (scalePool base s).Contains p ∨ (negatePool base s).Contains p ∨
    Crypto.BlsG2Affine.X86_64.constants (withCode s (Child.affine.base base)) p

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeMember base s p ∨ constantMember base s p ∨ (incoming s).Contains p
  exclusive p := (pointArea s).Contains p ∨ (frame s).Contains p

abbrev Read := Crypto.BlsFp6Mul.X86_64.Read
abbrev Write := Crypto.BlsFp6Mul.X86_64.Write

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : ∀ i : Image, loaded i.bytes (i.address cpu base) cpu
  rights : ∀ i : Image, CodeAuthority i.bytes (i.address cpu base) authority
  valid : ∀ i : Image, (i.extent cpu base).Valid
  permissions : ScopedAuthority (scope base cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  pointValid : (pointArea cpu).Valid
  pointAligned : (pointArea cpu).base.toNat % 8 = 0
  pointStack : (pointArea cpu).Disjoint (frame cpu)
  incomingValid : (incoming cpu).Valid
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  targets : ∀ child : Child, canonical (child.base base) = true
  links : ∀ child : Child, canonical (child.resume base) = true
  readPoint : Read (pointArea cpu) authority
  writePoint : Write (pointArea cpu) authority
  readStack : Read (frame cpu) authority
  writeStack : Write (frame cpu) authority
  readIncoming : Read (incoming cpu) authority
  readConstants : ∀ p, constantMember base cpu p → canonical p = true ∧ authority.readable p
  canonicalPoint : BlsG2Neg.Valid (Crypto.BlsPsi2.readPoint (byteView cpu.mem) (pointArea cpu).base)
  scalarValid : (scalarArea base).Valid
  scalarAligned : (scalarArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  scalarValue : (readLimbs cpu.mem (scalarArea base).base).value = scalar
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  scalePoolAligned : (scalePool base cpu).base.toNat % 8 = 0
  scalePoolValid : (scalePool base cpu).Valid
  scaleModulus : readLimbs cpu.mem (scalePool base cpu).base = modulusWords
  scaleInverse : cpu.mem.readSize .q ((scalePool base cpu).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolValid : (negatePool base cpu).Valid
  negateModulus : readLimbs cpu.mem (negatePool base cpu).base = modulusWords
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).Valid
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base.toNat % 8 = 0
  affineOneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).Valid
  affinePoolValid : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).Valid
  affinePoolAligned : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base.toNat % 8 = 0
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolValid : ∀ op, (affineMultiplyPool base cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (affineSquarePool base cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

structure Caller (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : ∀ i : Image, loaded i.bytes (i.address cpu base) cpu
  executeCode : ∀ (i : Image) (j : Nat), j < byteLength i.bytes →
    canonical (i.address cpu base + BitVec.ofNat 64 j) = true ∧
      authority.executable (i.address cpu base + BitVec.ofNat 64 j)
  valid : ∀ i : Image, (i.extent cpu base).Valid
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  pointValid : (pointArea cpu).Valid
  pointAligned : (pointArea cpu).base.toNat % 8 = 0
  pointStack : (pointArea cpu).Disjoint (frame cpu)
  incomingValid : (incoming cpu).Valid
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  targets : ∀ child : Child, canonical (child.base base) = true
  links : ∀ child : Child, canonical (child.resume base) = true
  readPoint : Read (pointArea cpu) authority
  writePoint : Write (pointArea cpu) authority
  readStack : Read (frame cpu) authority
  writeStack : Write (frame cpu) authority
  readIncoming : Read (incoming cpu) authority
  readConstants : ∀ p, constantMember base cpu p → canonical p = true ∧ authority.readable p
  canonicalPoint : BlsG2Neg.Valid (Crypto.BlsPsi2.readPoint (byteView cpu.mem) (pointArea cpu).base)
  scalarValid : (scalarArea base).Valid
  scalarAligned : (scalarArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  scalarValue : (readLimbs cpu.mem (scalarArea base).base).value = scalar
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  scalePoolAligned : (scalePool base cpu).base.toNat % 8 = 0
  scalePoolValid : (scalePool base cpu).Valid
  scaleModulus : readLimbs cpu.mem (scalePool base cpu).base = modulusWords
  scaleInverse : cpu.mem.readSize .q ((scalePool base cpu).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolValid : (negatePool base cpu).Valid
  negateModulus : readLimbs cpu.mem (negatePool base cpu).base = modulusWords
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).Valid
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base.toNat % 8 = 0
  affineOneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).Valid
  affinePoolValid : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).Valid
  affinePoolAligned : (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base.toNat % 8 = 0
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea false (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea false (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool false (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inverseAddValid : (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).Valid
  inverseNegateValid : (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).Valid
  inverseAddMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool false (affineInverseBase base cpu)).base = modulusWords
  inverseNegateMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool false (affineInverseBase base cpu)).base = modulusWords
  multiplyPoolValid : ∀ op, (affineMultiplyPool base cpu op).Valid
  multiplyModulus : ∀ op, readLimbs cpu.mem (affineMultiplyPool base cpu op).base = modulusWords
  multiplyInverse : cpu.mem.readSize .q ((affineMultiplyPool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squarePoolValid : ∀ op, (affineSquarePool base cpu op).Valid
  squareModulus : ∀ op, readLimbs cpu.mem (affineSquarePool base cpu op).base = modulusWords
  squareInverse : cpu.mem.readSize .q ((affineSquarePool base cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def callAuthority {base : Val} (c : Caller base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ codeMember base c.cpu p⟩

def clip {base : Val} (c : Caller base) : Invocation base := by
  have separate (p : Val) (exec : (callAuthority c).executable p)
      (write : (callAuthority c).writable p) : False :=
    c.separated p write.2 (.inl exec.2)
  exact {
    c with
    authority := callAuthority c
    rights := fun i => ⟨fun j fits => ⟨(c.executeCode i j fits).1, (c.executeCode i j fits).2,
      i, Crypto.ARM64.Imported.caller_region_contains_offset _ (c.valid i) j fits⟩, separate⟩
    wx := separate
    readPoint := fun p h => ⟨(c.readPoint p h).1, (c.readPoint p h).2, .inr (.inl h)⟩
    writePoint := fun p h => ⟨(c.writePoint p h).1, (c.writePoint p h).2, .inl h⟩
    readStack := fun p h => ⟨(c.readStack p h).1, (c.readStack p h).2, .inr (.inr h)⟩
    writeStack := fun p h => ⟨(c.writeStack p h).1, (c.writeStack p h).2, .inr h⟩
    readIncoming := fun p h => ⟨(c.readIncoming p h).1, (c.readIncoming p h).2, .inl (.inr (.inr h))⟩
    readConstants := fun p h => ⟨(c.readConstants p h).1, (c.readConstants p h).2, .inl (.inr (.inl h))⟩
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩
  }


def SamePublic (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ s.regs.get .rsp = t.regs.get .rsp ∧ s.regs.get .rdi = t.regs.get .rdi ∧
    s.mem.readSize .q (incoming s).base = t.mem.readSize .q (incoming t).base

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem scratch_shape (s : Cpu) : scratch s = xyArea (s.regs.get .rsp-248#64) := by
  unfold scratch frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem callSlot_start (s : Cpu) : (callSlot s).base = s.regs.get .rsp-248#64-8#64 := by
  change s.regs.get .rsp-1768#64+1512#64 = _
  bv_omega

end Crypto.BlsPsi2.X86_64
