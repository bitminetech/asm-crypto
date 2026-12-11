import Proofs.BlsG1InSubgroup.X86Stack
import Proofs.BlsFpAdd.X86StandardEqual

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment byteView)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Double (pointRegion readPoint decode onCurve)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority clipped_scoped clipped_subset
  clipped_readable clipped_writable clipped_code_authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid)

set_option maxRecDepth 16000

def imageRegion (adx : Bool) (base : Val) (image : LinkedImage) : Region :=
  ⟨(linkedFamily adx base).address image, byteLength ((linkedFamily adx base).bytes image)⟩

def codeAt (adx : Bool) (base : Val) (p : Val) : Prop :=
  ∃ i, (imageRegion adx base i).Contains p

def betaRegion (base : Val) : Region := ⟨base + 63048#64,48⟩

def mulPool (adx : Bool) (base : Val) : Region :=
  if adx then Crypto.BlsFpMul.X86_64.ADX.poolRegion (mulBase base)
  else Crypto.BlsFpMul.X86_64.StandardCall.poolRegion (mulBase base)

def addPool (base : Val) : Region :=
  Crypto.BlsFpAdd.X86_64.Standard.constantRegion (addBase base)

def scalarPoolAt (adx : Bool) (base p : Val) : Prop :=
  if adx then Crypto.BlsG1Mul.Standard.X86_64.ADX.literalAt (pointBase base) p
  else Crypto.BlsG1Mul.Standard.X86_64.literalAt (pointBase base) p

def literalAt (adx : Bool) (base p : Val) : Prop :=
  (scalarLiteralRegion base).Contains p ∨ (betaRegion base).Contains p ∨
    (mulPool adx base).Contains p ∨ (addPool base).Contains p ∨ scalarPoolAt adx base p

def inputRegion (s : Cpu) : Region := pointRegion (s.regs.get .rdi)
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi,8⟩

def scopeAt (adx : Bool) (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeAt adx base p ∨ literalAt adx base p ∨ (callerLink s).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (outputRegion s).Contains p ∨ (ownedStack s).Contains p

structure Invocation (adx : Bool) (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  loaded : ∀ i, loaded ((linkedFamily adx base).bytes i) ((linkedFamily adx base).address i) cpu
  codeValid : ∀ i, (imageRegion adx base i).Valid
  executable : ∀ p, codeAt adx base p → canonical p = true ∧ authority.executable p
  literalRead : ∀ p, literalAt adx base p → canonical p = true ∧ authority.readable p
  immutable : ∀ p, codeAt adx base p ∨ literalAt adx base p →
    ¬(scopeAt adx base cpu).exclusive p
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  stackValid : (fullStack cpu).Valid
  inputStack : (inputRegion cpu).Disjoint (fullStack cpu)
  outputStack : (outputRegion cpu).Disjoint (fullStack cpu)
  inputOutput : (inputRegion cpu).Disjoint (outputRegion cpu)
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  outputAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (fullStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  canonicalPoint : Crypto.BlsG1Neg.Valid (readPoint (byteView cpu.mem) (cpu.regs.get .rdi))
  curve : onCurve (decode (readPoint (byteView cpu.mem) (cpu.regs.get .rdi)))

def Invocation.clipped {adx : Bool} {base : Val} (c : Invocation adx base) : Authority :=
  clippedAuthority c.authority (scopeAt adx base c.cpu) (codeAt adx base)

def Invocation.Environment {adx : Bool} {base : Val} (c : Invocation adx base) :=
  Crypto.X86_64.Environment (scopeAt adx base c.cpu)

theorem Invocation.scoped {adx : Bool} {base : Val} (c : Invocation adx base) :
    ScopedAuthority (scopeAt adx base c.cpu) c.clipped :=
  clipped_scoped _ _ _ (fun _ hit => .inl (.inl hit))

theorem Invocation.image_held {adx : Bool} {base : Val} (c : Invocation adx base) (r : LinkedImage)
    (j : Nat) (inside : j < byteLength ((linkedFamily adx base).bytes r)) :
    codeAt adx base ((linkedFamily adx base).address r + BitVec.ofNat 64 j) :=
  ⟨r, caller_region_contains_offset _ (c.codeValid r) j inside⟩

theorem Invocation.code_rights {adx : Bool} {base : Val} (c : Invocation adx base) (r : LinkedImage) :
    CodeAuthority ((linkedFamily adx base).bytes r) ((linkedFamily adx base).address r) c.clipped := by
  have grants := clipped_code_authority c.authority (scopeAt adx base c.cpu) (codeAt adx base)
    _ _ (fun j h => c.executable _ (c.image_held r j h))
    (c.image_held r) (fun p hit => c.immutable p (.inl hit))
  exact ⟨grants.code, grants.separate⟩

theorem Invocation.link_read {adx : Bool} {base : Val} (c : Invocation adx base)
    (p : Val) (inside : (callerLink c.cpu).Contains p) : canonical p = true ∧ c.clipped.readable p := by
  have stack := c.readStack p (slice_inside _ _ _ c.stackValid (by change _ ≤ 2288; decide) (by decide) p
    (caller_link_slice c.cpu ▸ inside))
  exact ⟨stack.1, stack.2, .inl (.inr (.inr (.inl inside)))⟩

theorem Invocation.stack_read {adx : Bool} {base : Val} (c : Invocation adx base)
    (p : Val) (inside : (ownedStack c.cpu).Contains p) : canonical p = true ∧ c.clipped.readable p := by
  have stack := c.readStack p (slice_inside _ _ _ c.stackValid (by change _ ≤ 2288; decide) (by decide) p inside)
  exact ⟨stack.1, stack.2, .inr (.inr inside)⟩

theorem Invocation.stack_write {adx : Bool} {base : Val} (c : Invocation adx base)
    (p : Val) (inside : (ownedStack c.cpu).Contains p) : canonical p = true ∧ c.clipped.writable p :=
  let r := c.writeStack p inside
  ⟨r.1, r.2, .inr inside⟩

theorem Invocation.literal_read {adx : Bool} {base : Val} (c : Invocation adx base)
    (p : Val) (inside : literalAt adx base p) : canonical p = true ∧ c.clipped.readable p :=
  let r := c.literalRead p inside
  ⟨r.1, r.2, .inl (.inr (.inl inside))⟩

theorem Invocation.input_read {adx : Bool} {base : Val} (c : Invocation adx base)
    (p : Val) (inside : (inputRegion c.cpu).Contains p) : canonical p = true ∧ c.clipped.readable p :=
  let r := c.readInput p inside
  ⟨r.1, r.2, .inl (.inr (.inr (.inr inside)))⟩

#print axioms Invocation.code_rights
#print axioms Invocation.stack_read
#print axioms Invocation.stack_write

end Crypto.BlsG1InSubgroup.X86_64
