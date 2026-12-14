import Proofs.BlsFp2Sqrt.X86Calls
import Proofs.BlsFp2Inverse.X86Linked
import Proofs.BlsFp2Sqrt.Montgomery

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_valid regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)

def inputArea (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def outputArea (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩
def returnArea (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 1264
def workArea (s : Cpu) : Region := regionSlice (frame s) 1016 192
def slot (s : Cpu) (i : Fin 4) : Region := regionSlice (frame s) (1016 + 48 * Fin.val i) 48
def savedArea (s : Cpu) : Region := regionSlice (frame s) 1216 48

def inverseAt (base : Val) : Val := base + BitVec.ofInt 64 x86InverseDelta
def powerAt (base : Val) : Val := base + BitVec.ofInt 64 powerDelta
def multiplyAt (base : Val) : Val := base + BitVec.ofInt 64 x86MulDelta
def additionAt (base : Val) : Val := base + BitVec.ofInt 64 x86AddDelta
def exponentArea (base : Val) : Region := ⟨base + BitVec.ofInt 64 x86ExponentDelta, 48⟩
def halfArea (base : Val) : Region := ⟨base + BitVec.ofInt 64 x86HalfDelta, 48⟩
def inverseExponent (base : Val) := BlsFpInverse.X86_64.Standard.exponentArea (inverseAt base)
def oneArea (base : Val) := BlsFpPow.X86_64.Standard.oneArea build.adx (powerAt base)
def poolArea (base : Val) := BlsFpPow.X86_64.Standard.poolArea build.adx (powerAt base)
def addPool (base : Val) : Region := ⟨additionAt base + BitVec.ofNat 64 BlsFpAdd.StandardImage.x86ModulusOffset, 48⟩

inductive Image where
  | wrapper | multiply | addition | power | inverse

def codeBytes : Image → List (Array UInt8)
  | .wrapper => wrapperBytes
  | .multiply => if build.adx then BlsFpMul.Standard.x86ADXInstructions else BlsFpMul.Standard.x86Instructions
  | .addition => BlsFpAdd.StandardImage.x86Instructions
  | .power => BlsFpPow.X86_64.Standard.instructions build.adx
  | .inverse => BlsFpInverse.X86_64.Standard.instructions build.adx

def codeBase (base : Val) : Image → Val
  | .wrapper => base
  | .multiply => multiplyAt base
  | .addition => additionAt base
  | .power => powerAt base
  | .inverse => inverseAt base

def codeArea (base : Val) (i : Image) : Region := ⟨codeBase base i, byteLength (codeBytes i)⟩

def constants (base p : Val) : Prop :=
  (exponentArea base).Contains p ∨ (halfArea base).Contains p ∨ (inverseExponent base).Contains p ∨
    (oneArea base).Contains p ∨ (poolArea base).Contains p ∨ (addPool base).Contains p

def scope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ i, (codeArea base i).Contains p) ∨ constants base p ∨ (returnArea s).Contains p ∨
    ((inputArea s).Contains p ∧ ¬(outputArea s).Contains p)
  exclusive p := (frame s).Contains p ∨ (outputArea s).Contains p

def inputValue (s : Cpu) : BlsFp2Add.Element :=
  ⟨(readLimbs s.mem (inputArea s).base).bytes, (readLimbs s.mem ((inputArea s).base+48#64)).bytes⟩

def accepted (s : Cpu) : Bool := (reference (inputValue s)).isSome

structure Resources (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  active : cpu.ms = none
  loaded : ∀ i, Crypto.X86_64.FieldReplay.loaded (codeBytes i) (codeBase base i) cpu
  executeCode : ∀ i j, j < byteLength (codeBytes i) → canonical (codeBase base i + BitVec.ofNat 64 j) = true ∧ authority.executable (codeBase base i + BitVec.ofNat 64 j)
  codeValid : ∀ i, (codeArea base i).Valid
  childPC : ∀ i, canonical (codeBase base i) = true
  returnPC : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  stackAvailable : 1264 ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  input : Readable (inputArea cpu) authority
  returnSlot : Readable (returnArea cpu) authority
  exponent : Readable (exponentArea base) authority
  half : Readable (halfArea base) authority
  inverseLiteral : Readable (inverseExponent base) authority
  one : Readable (oneArea base) authority
  addLiteral : Readable (addPool base) authority
  pool : Readable (poolArea base) authority
  outputValid : (outputArea cpu).Valid
  stackRead : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (frame cpu).Contains p → canonical p = true ∧ authority.writable p
  outputWrite : accepted cpu = true → ∀ p, (outputArea cpu).Contains p → canonical p = true ∧ authority.writable p
  outputInput : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  exclusiveShared : ∀ p, (scope base cpu).exclusive p → ¬
    ((∃ i, (codeArea base i).Contains p) ∨ constants base p ∨ (returnArea cpu).Contains p)
  alignedInput : (inputArea cpu).base.toNat % 8 = 0
  alignedOutput : (outputArea cpu).base.toNat % 8 = 0
  alignedExponent : (exponentArea base).base.toNat % 8 = 0
  alignedHalf : (halfArea base).base.toNat % 8 = 0
  alignedInverse : (inverseExponent base).base.toNat % 8 = 0
  alignedAdd : (addPool base).base.toNat % 8 = 0
  alignedPool : (poolArea base).base.toNat % 8 = 0
  canonicalInput : (readLimbs cpu.mem (inputArea cpu).base).value < modulus ∧
    (readLimbs cpu.mem ((inputArea cpu).base + 48#64)).value < modulus
  exponentValue : (readLimbs cpu.mem (exponentArea base).base).value = BlsFpSqrt.exponent
  halfValue : (readLimbs cpu.mem (halfArea base).base).value = BlsFp6Mul.fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  inversePower : (readLimbs cpu.mem (inverseExponent base).base).value = modulus - 2
  oneValue : (readLimbs cpu.mem (oneArea base).base).value = BlsFpPow.montgomeryOne
  addValue : readLimbs cpu.mem (addPool base).base = modulusWords
  modulusValue : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseValue : cpu.mem.readSize .q ((poolArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

structure Invocation (base : Val) extends Resources base where
  codeRights : ∀ i, CodeAuthority (codeBytes i) (codeBase base i) authority
  permissions : ScopedAuthority (scope base cpu) authority

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_address (s : Cpu) : (workArea s).base = s.regs.get .rsp - 248#64 := by
  change s.regs.get .rsp - 1264#64 + 1016#64 = s.regs.get .rsp - 248#64
  bv_omega

theorem power_product (base : Val) : BlsFpPow.X86_64.Standard.calleeBase build.adx (powerAt base) = multiplyAt base := by
  unfold BlsFpPow.X86_64.Standard.calleeBase powerAt multiplyAt
  rw [BitVec.add_assoc]
  unfold powerDelta
  cases build.adx <;> rfl

theorem inverse_power (base : Val) : BlsFpInverse.X86_64.Standard.powAt build.adx (inverseAt base) = powerAt base := by
  unfold BlsFpInverse.X86_64.Standard.powAt inverseAt powerAt
  rw [BitVec.add_assoc]
  unfold powerDelta
  cases build.adx <;> rfl

end Crypto.BlsFp2Sqrt.X86_64
