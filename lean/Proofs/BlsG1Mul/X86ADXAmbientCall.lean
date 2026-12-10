import Proofs.BlsG1Mul.X86ADXSerial
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace work_slice saved_slice owned_slice link_slice
  work_inside_owned saved_inside_owned capture_frame loaded_from_cells pool_words_from_cells pool_inverse_from_cells
  clippedAuthority clipped_code_authority clipped_scoped clipped_readable clipped_writable)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def imageRegion (base : Val) (i : Image) : Region :=
  ⟨(family base).address i,byteLength ((family base).bytes i)⟩

def imageAt (base : Val) (p : Val) := ∃ i, (imageRegion base i).Contains p

def literalAt (base : Val) (p : Val) :=
  (∃ op, (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).Contains p) ∨
  (∃ op, (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).Contains p) ∨
  (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).Contains p

def pointInput (s : Cpu) := pointRegion (s.regs.get .rdi)
def scalarInput (s : Cpu) : Region := ⟨s.regs.get .rsi,32⟩
def pointOutput (s : Cpu) := pointRegion (s.regs.get .rdx)

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := imageAt base p ∨ literalAt base p ∨ (entryLink s).Contains p ∨
    (pointInput s).Contains p ∨ (scalarInput s).Contains p
  exclusive p := (pointOutput s).Contains p ∨ (callerOwned s).Contains p

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : ∀ i, loaded ((family base).bytes i) ((family base).address i) cpu
  imageValid : ∀ i, (imageRegion base i).Valid
  codeAccess : ∀ i j, j < byteLength ((family base).bytes i) →
    canonical ((family base).address i+BitVec.ofNat 64 j) = true ∧
      authority.executable ((family base).address i+BitVec.ofNat 64 j)
  immutable : ∀ addr, imageAt base addr ∨ literalAt base addr → ¬(scopeAt base cpu).exclusive addr
  doublePoolValid : ∀ op, (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).Valid
  addPoolValid : ∀ op, (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).Valid
  oneValid : (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).Valid
  literalRead : ∀ p, literalAt base p → canonical p = true ∧ authority.readable p
  doubleModulus : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) op).base = modulusWords
  addModulus : ∀ op, readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) op).base = modulusWords
  doubleInverse : cpu.mem.readSize .q ((Crypto.BlsG1Double.Standard.X86_64.ADX.poolRegion (doubleBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  addInverse : cpu.mem.readSize .q ((Crypto.BlsG1Add.Standard.X86_64.ADX.poolRegion (addBase base) .mul).base+48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  one : (readWords (byteView cpu.mem) (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).base).value = 2^384 % modulus
  stackLinkValid : (stackAndLink cpu).Valid
  outputValid : (pointOutput cpu).Valid
  pointValid : (pointInput cpu).Valid
  scalarValid : (scalarInput cpu).Valid
  stackOutput : (callerOwned cpu).Disjoint (pointOutput cpu)
  stackPoint : (callerOwned cpu).Disjoint (pointInput cpu)
  stackScalar : (callerOwned cpu).Disjoint (scalarInput cpu)
  outputLink : (pointOutput cpu).Disjoint (entryLink cpu)
  outputPoint : (pointOutput cpu).Disjoint (pointInput cpu)
  outputScalar : (pointOutput cpu).Disjoint (scalarInput cpu)
  stackRead : ∀ p, (callerOwned cpu).Contains p → canonical p = true ∧ authority.readable p
  stackWrite : ∀ p, (callerOwned cpu).Contains p → canonical p = true ∧ authority.writable p
  readLink : ∀ p, (entryLink cpu).Contains p → canonical p = true ∧ authority.readable p
  readPoint : ∀ p, (pointInput cpu).Contains p → canonical p = true ∧ authority.readable p
  readScalar : ∀ p, (scalarInput cpu).Contains p → canonical p = true ∧ authority.readable p
  writeOutput : ∀ p, (pointOutput cpu).Contains p → canonical p = true ∧ authority.writable p
  alignedSP : (cpu.regs.get .rsp).toNat % 16 = 8
  alignedOutput : (cpu.regs.get .rdx).toNat % 8 = 0
  target : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  doubleTarget : canonical (doubleBase base) = true
  addTarget : canonical (addBase base) = true
  doubleCallee : ∀ stage ∈ Crypto.BlsG1Double.Standard.stages, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.callee (doubleBase base) stage) = true
  doubleResume : ∀ off ∈ Crypto.BlsG1Double.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Double.Standard.X86_64.ADX.resume (doubleBase base) off) = true
  addCallee : ∀ stage ∈ Crypto.BlsG1Add.Standard.stages, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.callee (addBase base) stage) = true
  addResume : ∀ off ∈ Crypto.BlsG1Add.StandardImage.x86ADXCalls, canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) off) = true
  addDouble : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .double) = true
  addSelector : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.Image.address (addBase base) .selector) = true
  doubleReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 792) = true
  selectorReturn : canonical (Crypto.BlsG1Add.Standard.X86_64.ADX.resume (addBase base) 806) = true
  canonicalInput : Crypto.BlsG1Neg.Valid (Crypto.BlsG1Double.readPoint (byteView cpu.mem) (cpu.regs.get .rdi))
  curve : onCurve (decode (Crypto.BlsG1Double.readPoint (byteView cpu.mem) (cpu.regs.get .rdi)))

def Call.clipped {base : Val} (c : Call base) : Authority :=
  clippedAuthority c.authority (scopeAt base c.cpu) (imageAt base)

theorem Call.scoped {base : Val} (c : Call base) :
    Crypto.HMACSHA256.X86_64.ScopedAuthority (scopeAt base c.cpu) c.clipped :=
  clipped_scoped _ _ _ (fun _ hit => .inl (.inl hit))

theorem Call.codeHeld {base : Val} (c : Call base) (i : Image) (j : Nat)
    (h : j < byteLength ((family base).bytes i)) :
    (scopeAt base c.cpu).protected ((family base).address i+BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i,caller_region_contains_offset _ (c.imageValid i) j h⟩)

theorem Call.callerValid {base : Val} (c : Call base) : (callerOwned c.cpu).Valid := by
  rw [owned_slice]
  exact slice_valid _ _ _ c.stackLinkValid (by decide : 0+1880 ≤ 1888) (by decide)

theorem Call.savedValid {base : Val} (c : Call base) : (entrySaved c.cpu).Valid := by
  rw [saved_slice]
  exact slice_valid _ _ _ c.callerValid (by decide : 1832+48 ≤ 1880) (by decide)

theorem Call.linkValid {base : Val} (c : Call base) : (entryLink c.cpu).Valid := by
  rw [link_slice]
  exact slice_valid _ _ _ c.stackLinkValid (by decide : 1880+8 ≤ 1888) (by decide)

theorem Call.workValid {base : Val} (c : Call base) : (childWorkspace (activeStack c.cpu)).Valid := by
  rw [work_slice]
  exact slice_valid _ _ _ c.callerValid (by decide : 0+1824 ≤ 1880) (by decide)

theorem Call.codeRights {base : Val} (c : Call base) :
    Crypto.Poly1305.X86_64.CodeAuthority instructions base c.clipped :=
  clipped_code_authority _ _ _ _ _ (c.codeAccess .main)
    (fun j h => ⟨.main,caller_region_contains_offset _ (c.imageValid .main) j h⟩)
    (fun p hit => c.immutable p (.inl hit))

end Crypto.BlsG1Mul.Standard.X86_64.ADX
