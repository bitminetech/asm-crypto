import Proofs.KzgBatchInverse.Scratch
import Proofs.KzgBatchInverse.X86InverseCall

namespace Crypto.Kzg.BatchInverse.X86_64.Inversion
open Crypto.Kzg.FrPow.X86_64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrMul.X86_64 (poolRegion correctionConstants constantWord)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)

open Crypto.X86_64 (byteView)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Crypto.Kzg.FrInverse (inverseExponent)
open Crypto.Kzg.FrPow (ExponentWords)

def powerAt (base : Address) := Inverse.powerBase base
def exponent (base : Address) : Region := ⟨Inverse.exponentBase base,32⟩

structure Constants (f : Stack) (base : Address) (authority : Authority) (cpu : Cpu) : Prop where
  invCode : Crypto.Poly1305.X86_64.loaded Crypto.Kzg.FrInverse.Qualified.x86Prefix base cpu
  invExec : ∀ i < 15, canonical (base + BitVec.ofNat 64 i) = true ∧ authority.executable (base + BitVec.ofNat 64 i)
  invExtent : (Inverse.codeArea base).Valid
  invAway : f.area.Disjoint (Inverse.codeArea base)
  code : ∀ w : Wrapper, loaded w.bytes (w.address (powerAt base)) cpu
  codeExtent : ∀ w : Wrapper, (codeArea w (powerAt base)).Valid
  codeAccess : ∀ (w : Wrapper) i, i < byteLength w.bytes →
    canonical (w.address (powerAt base) + BitVec.ofNat 64 i) = true ∧ authority.executable (w.address (powerAt base) + BitVec.ofNat 64 i)
  product : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress (powerAt base)) cpu
  productExtent : (multiplyArea (powerAt base)).Valid
  productAccess : ∀ i, i < byteLength mulInstructions →
    canonical (multiplyAddress (powerAt base) + BitVec.ofNat 64 i) = true ∧ authority.executable (multiplyAddress (powerAt base) + BitVec.ofNat 64 i)
  oneExtent : (linkedOne (powerAt base)).Valid
  oneRead : ∀ p, (linkedOne (powerAt base)).Contains p → canonical p = true ∧ authority.readable p
  oneMatch : readLimbs cpu.mem (linkedOne (powerAt base)).base = oneWords
  expExtent : (exponent base).Valid
  expRead : ∀ p, (exponent base).Contains p → canonical p = true ∧ authority.readable p
  poolExtent : (poolRegion (multiplyAddress (powerAt base))).Valid
  poolRead : ∀ p, (poolRegion (multiplyAddress (powerAt base))).Contains p → canonical p = true ∧ authority.readable p
  modulusMatches : pack (correctionConstants cpu (multiplyAddress (powerAt base))) = modulus
  inverseMatches : constantWord cpu (multiplyAddress (powerAt base)) 32 = BitVec.ofNat 64 negInverse
  codeAway : ∀ w, f.area.Disjoint (codeArea w (powerAt base))
  mulAway : f.area.Disjoint (multiplyArea (powerAt base))
  poolAway : f.area.Disjoint (poolRegion (multiplyAddress (powerAt base)))
  oneAway : f.area.Disjoint (linkedOne (powerAt base))
  expAway : f.area.Disjoint (exponent base)
  literal : (ExponentWords.ofNat (readLimbs cpu.mem (exponent base).base).value).value = inverseExponent

structure Parameters (r : Request) (f : Stack) (base : Address) (authority : Authority) (cpu : Cpu) : Prop where
  layout : Layout r f
  room : 208 ≤ f.child
  sp : cpu.regs.get .rsp = f.low - 8#64
  live : cpu.ms = none
  returnTarget : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  read : ∀ p, f.area.Contains p → canonical p = true ∧ authority.readable p
  write : ∀ p, f.area.Contains p → canonical p = true ∧ authority.writable p
  pc : cpu.rip = base
  src : cpu.regs.get .rdi = f.product.base
  dst : cpu.regs.get .rsi = f.inverse.base

variable {r : Request} {f : Stack} {base : Address} {authority : Authority} {cpu : Cpu}

theorem Constants.admit (c : Constants f base authority cpu) (h : Parameters r f base authority cpu) :
    Support r f base authority cpu := by
  have ex : exponentInput (Inverse.entered base cpu) = exponent base := by
    simp (config := {decide := true}) [exponentInput,exponent,Inverse.entered,Inverse.located,Inverse.moved]
  have first : inputArea (Inverse.entered base cpu) = f.product := by
    have src := h.src
    simp (config := {decide := true}) [inputArea,Inverse.entered,Inverse.located,Inverse.moved,src,Stack.product]
  have last : outputArea (Inverse.entered base cpu) = f.inverse := by
    simp (config := {decide := true}) [outputArea,Inverse.entered,Inverse.located,Inverse.moved,h.dst,Stack.inverse]
  refine {
    pc := h.pc
    code := c.invCode
    exec := c.invExec
    extent := c.invExtent
    away := c.invAway
    src := h.src
    dst := h.dst
    power := ?_
    exponent := ?_
  }
  · exact {
      layout := h.layout
      room := h.room
      sp := h.sp
      src := first
      dst := last
      pc := rfl
      live := h.live
      code := c.code
      codeExtent := c.codeExtent
      codeAccess := c.codeAccess
      product := c.product
      productExtent := c.productExtent
      productAccess := c.productAccess
      returnTarget := h.returnTarget
      oneExtent := c.oneExtent
      oneRead := c.oneRead
      oneMatch := c.oneMatch
      expExtent := by rw [ex]; exact c.expExtent
      expRead := by rw [ex]; exact c.expRead
      poolExtent := c.poolExtent
      poolRead := c.poolRead
      modulusMatches := c.modulusMatches
      inverseMatches := c.inverseMatches
      read := h.read
      write := h.write
      codeAway := c.codeAway
      mulAway := c.mulAway
      poolAway := c.poolAway
      oneAway := c.oneAway
      expAway := by rw [ex]; exact c.expAway
    }
  · unfold exponentAt
    rw [ex]
    exact c.literal

end Crypto.Kzg.BatchInverse.X86_64.Inversion
