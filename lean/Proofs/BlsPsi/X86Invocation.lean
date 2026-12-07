import Proofs.BlsPsi.X86Dispatch
import Proofs.BlsPsi2.Layout
import Proofs.BlsG2Affine.X86Invocation
import Proofs.BlsFp2Mul.X86Invocation
import Proofs.BlsFpNeg.X86Equal
import Proofs.BlsPsi.Arithmetic

namespace Crypto.BlsPsi.X86_64

open X86 Crypto.Baseline
open Crypto.BlsPsi2 (stateArea readCoordinate montgomeryOne)
open Crypto.X86_64 (byteView)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def withCode (s : Cpu) (base : Val) : Cpu := {s with rip := base}

inductive Image where
  | wrapper
  | affine (i : Crypto.BlsG2Affine.X86_64.Image)
  | multiply (i : Crypto.BlsFp2Mul.X86_64.Image)
  | negate

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .affine i => i.bytes
  | .multiply i => i.bytes
  | .negate => Crypto.BlsFpNeg.x86Instructions

def Image.address (i : Image) (s : Cpu) (base : Val) : Val :=
  match i with
  | .wrapper => base
  | .affine i => i.address (withCode s (Child.affine.base base))
  | .multiply i => i.address (withCode s (Child.mulX.base base))
  | .negate => Child.negX.base base

def Image.extent (i : Image) (s : Cpu) (base : Val) : Region := ⟨i.address s base,byteLength i.bytes⟩

def stackBytes : Nat := 1864
def pointArea (s : Cpu) : Region := stateArea (s.regs.get .rdi)
def resultArea (s : Cpu) : Region := stateArea (s.regs.get .rsi)
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) stackBytes
def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def affineFrame (s : Cpu) : Region := regionSlice (frame s) 0 1512
def callSlot (s : Cpu) : Region := regionSlice (frame s) 1512 8
def scratch (s : Cpu) : Region := regionSlice (frame s) 1520 288
def saved (s : Cpu) : Region := regionSlice (frame s) 1816 48

def multipliersArea (base : Val) : Region := ⟨base+BitVec.ofInt 64 x86MultipliersDelta,192⟩
def oneArea (base : Val) : Region := ⟨base+BitVec.ofInt 64 x86OneDelta,48⟩
def mulPool (base : Val) (s : Cpu) : Region :=
  Crypto.BlsFp2Mul.X86_64.poolRegion (withCode s (Child.mulX.base base))
def negatePool (base : Val) : Region := Crypto.BlsFpNeg.X86_64.constantRegion (Child.negX.base base)
def affineInverseBase (base : Val) (s : Cpu) : Val :=
  Crypto.BlsG2Affine.X86_64.inverseBase (withCode s (Child.affine.base base))
def codeMember (base : Val) (s : Cpu) (p : Val) : Prop :=
  ∃ i : Image, (i.extent s base).Contains p

def constantMember (base : Val) (s : Cpu) (p : Val) : Prop :=
  (multipliersArea base).Contains p ∨ (oneArea base).Contains p ∨
    (mulPool base s).Contains p ∨ (negatePool base).Contains p ∨
    Crypto.BlsFp2Inverse.X86_64.constants (affineInverseBase base s) p

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeMember base s p ∨ constantMember base s p ∨ (incoming s).Contains p ∨ (pointArea s).Contains p
  exclusive p := (resultArea s).Contains p ∨ (frame s).Contains p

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
  resultValid : (resultArea cpu).Valid
  resultAligned : (resultArea cpu).base.toNat % 8 = 0
  resultStack : (resultArea cpu).Disjoint (frame cpu)
  resultPoint : (resultArea cpu).Disjoint (pointArea cpu)
  incomingValid : (incoming cpu).Valid
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  targets : ∀ child : Child, canonical (child.base base) = true
  links : ∀ child : Child, canonical (child.resume base) = true
  readPoint : Read (pointArea cpu) authority
  writeResult : Write (resultArea cpu) authority
  readStack : Read (frame cpu) authority
  writeStack : Write (frame cpu) authority
  readIncoming : Read (incoming cpu) authority
  readConstants : ∀ p, constantMember base cpu p → canonical p = true ∧ authority.readable p
  canonicalPoint : BlsG2Neg.Valid (Crypto.BlsPsi2.readPoint (byteView cpu.mem) (pointArea cpu).base)
  multipliersValid : (multipliersArea base).Valid
  multipliersAligned : (multipliersArea base).base.toNat % 8 = 0
  oneValid : (oneArea base).Valid
  xMultiplierValue : readCoordinate (byteView cpu.mem) (multipliersArea base).base = xMultiplier
  yMultiplierValue : readCoordinate (byteView cpu.mem) ((multipliersArea base).base+96#64) = yMultiplier
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  mulPoolValid : (mulPool base cpu).Valid
  mulModulus : readLimbs cpu.mem (mulPool base cpu).base = modulusWords
  mulInverse : cpu.mem.readSize .q ((mulPool base cpu).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  negatePoolValid : (negatePool base).Valid
  negateModulus : readLimbs cpu.mem (negatePool base).base = modulusWords
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea (affineInverseBase base cpu)).Valid
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea (affineInverseBase base cpu)).base.toNat % 8 = 0
  affineOneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea (affineInverseBase base cpu)).Valid
  affinePoolValid : (Crypto.BlsFp2Inverse.X86_64.pool (affineInverseBase base cpu)).Valid
  affinePoolAligned : (Crypto.BlsFp2Inverse.X86_64.pool (affineInverseBase base cpu)).base.toNat % 8 = 0
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea (affineInverseBase base cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus-2
  affineOneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea (affineInverseBase base cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  affinePoolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool (affineInverseBase base cpu)).base =
    modulusWords
  affineInverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool (affineInverseBase base cpu)).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def SamePublic (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ s.regs.get .rsp = t.regs.get .rsp ∧ s.regs.get .rdi = t.regs.get .rdi ∧
    s.regs.get .rsi = t.regs.get .rsi ∧
    s.mem.readSize .q (incoming s).base = t.mem.readSize .q (incoming t).base

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem scratch_shape (s : Cpu) : scratch s = stateArea (s.regs.get .rsp-344#64) := by
  unfold scratch frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem callSlot_start (s : Cpu) : (callSlot s).base = s.regs.get .rsp-344#64-8#64 := by
  change s.regs.get .rsp-1864#64+1512#64 = _
  bv_omega

end Crypto.BlsPsi.X86_64
