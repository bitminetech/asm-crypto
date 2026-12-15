import Proofs.KzgBatchInverse.Scratch
import Proofs.KzgBatchInverse.RISCVInverseCall

namespace Crypto.Kzg.BatchInverse.RISCV64.Inversion
open Crypto.Kzg.FrPow.RISCV64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Crypto.Baseline
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (CodeGrants)


set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Crypto.Kzg.FrInverse (inverseExponent)
open Crypto.Kzg.FrPow (ExponentWords)

def powerAt (base : Address) := Crypto.Kzg.FrInverse.Qualified.RISCV64.powerBase base
def exponent (base : Address) : Region := ⟨Crypto.Kzg.FrInverse.Qualified.RISCV64.exponentBase base,32⟩

structure Constants (f : Stack) (base : Address) (cpu : CPU) : Prop where
  invCode : Crypto.Keccak256.CodeLoaded (readCode cpu.mem) base Crypto.Kzg.FrInverse.Qualified.riscvPrefix
  invAlign : base.toNat % 2 = 0
  invExtent : (Inverse.prefixRegion base).Valid
  invAway : f.area.Disjoint (Inverse.prefixRegion base)
  code : LinkedCodeLoaded (powerAt base) cpu.mem
  codeValid : ∀ r : Routine, (codeArea (powerAt base) r).Valid
  exec : ∀ r : Routine, cpu.mem.canExec (codeArea (powerAt base) r).base (codeArea (powerAt base) r).bytes = true
  codeAlignment : ∀ r : Routine, (r.address (powerAt base)).toNat % 2 = 0
  exponentExtent : (exponent base).Valid
  exponentAligned : (exponent base).base.toNat % 8 = 0
  exponentRead : ∀ p, (exponent base).Contains p → cpu.mem.canRead p 1 = true
  oneExtent : (linkedOne (powerAt base)).Valid
  oneAligned : (linkedOne (powerAt base)).base.toNat % 8 = 0
  oneRead : ∀ p, (linkedOne (powerAt base)).Contains p → cpu.mem.canRead p 1 = true
  oneMatch : readLimbs cpu.mem (linkedOne (powerAt base)).base = oneWords
  poolExtent : (modulusArea (powerAt base)).Valid
  poolAligned : (modulusArea (powerAt base)).base.toNat % 8 = 0
  poolRead : ∀ p, (modulusArea (powerAt base)).Contains p → cpu.mem.canRead p 1 = true
  modulusMatch : readLimbs cpu.mem (modulusArea (powerAt base)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((modulusArea (powerAt base)).base + 32#64) = BitVec.ofNat 64 negInverse
  codeAway : ∀ i, f.area.Disjoint (codeArea (powerAt base) i)
  poolAway : f.area.Disjoint (modulusArea (powerAt base))
  oneAway : f.area.Disjoint (linkedOne (powerAt base))
  expAway : f.area.Disjoint (exponent base)
  literal : (ExponentWords.ofNat (readLimbs cpu.mem (exponent base).base).value).value = inverseExponent

structure Parameters (r : Request) (f : Stack) (base : Address) (cpu : CPU) : Prop where
  layout : Layout r f
  room : 288 ≤ f.child
  sp : cpu.reg 2#5 = f.low
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  read : ∀ p, f.area.Contains p → cpu.mem.canRead p 1 = true
  write : ∀ p, f.area.Contains p → cpu.mem.canWrite p 1 = true
  pc : cpu.pc = base
  src : cpu.reg 10 = f.product.base
  dst : cpu.reg 11 = f.inverse.base

variable {r : Request} {f : Stack} {base : Address} {cpu : CPU}

theorem Constants.admit (c : Constants f base cpu) (h : Parameters r f base cpu) :
    Support r f base cpu := by
  have mem := Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_mem cpu
  have ex : exponentInput (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered cpu) = exponent base := by
    change Region.mk ((Crypto.Kzg.FrInverse.Qualified.RISCV64.entered cpu).reg 11) 32 = _
    unfold exponent
    rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_exponent,h.pc]
  have first : sourceArea (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered cpu) = f.product := by
    have src := h.src
    change Region.mk ((Crypto.Kzg.FrInverse.Qualified.RISCV64.entered cpu).reg 10) 32 = _
    rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_source,src]
    rfl
  have last : resultArea (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered cpu) = f.inverse := by
    change Region.mk ((Crypto.Kzg.FrInverse.Qualified.RISCV64.entered cpu).reg 12) 32 = _
    rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_result,h.dst]
    rfl
  refine {
    pc := h.pc
    code := c.invCode
    align := c.invAlign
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
      sp := by rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved cpu 2#5 (by decide) (by decide)];exact h.sp
      src := first
      dst := last
      pc := by rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_pc,h.pc]
      code := by rw [mem]; exact c.code
      codeValid := c.codeValid
      exec := by rw [mem]; exact c.exec
      codeAlignment := c.codeAlignment
      returnAligned := by rw [Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved cpu 1#5 (by decide) (by decide)];exact h.returnAligned
      exponentExtent := by rw [ex]; exact c.exponentExtent
      exponentAligned := by rw [ex]; exact c.exponentAligned
      exponentRead := by rw [ex,mem]; exact c.exponentRead
      oneExtent := c.oneExtent
      oneAligned := c.oneAligned
      oneRead := by rw [mem]; exact c.oneRead
      oneMatch := by rw [mem]; exact c.oneMatch
      poolExtent := c.poolExtent
      poolAligned := c.poolAligned
      poolRead := by rw [mem]; exact c.poolRead
      modulusMatch := by rw [mem]; exact c.modulusMatch
      inverseMatch := by rw [mem]; exact c.inverseMatch
      read := by rw [mem]; exact h.read
      write := by rw [mem]; exact h.write
      codeAway := c.codeAway
      poolAway := c.poolAway
      oneAway := c.oneAway
      expAway := by rw [ex]; exact c.expAway
    }
  · unfold exponentAt
    rw [ex,mem]
    exact c.literal

end Crypto.Kzg.BatchInverse.RISCV64.Inversion
