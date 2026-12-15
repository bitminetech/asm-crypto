import Proofs.KzgBatchInverse.Scratch
import Proofs.KzgBatchInverse.ARMInverseCall

namespace Crypto.Kzg.BatchInverse.ARM64.Inversion
open Crypto.Kzg.FrPow.ARM64
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_canRead writeWords_canWrite)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrInverse.ARM64 (read_block write_block write_other_word write_other_words)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)


set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Crypto.Kzg.FrInverse (inverseExponent)
open Crypto.Kzg.FrPow (ExponentWords)

def powerAt (base : Address) := Crypto.Kzg.FrInverse.Qualified.ARM64.power base
def exponent (base : Address) : Region := ⟨Crypto.Kzg.FrInverse.Qualified.ARM64.literal base,32⟩

structure Constants (f : Stack) (base : Address) (cpu : State) : Prop where
  invCode : (Crypto.Kzg.FrInverse.Qualified.ARM64.inverseImage base).CodeLoaded cpu.mem
  invExtent : (Crypto.Kzg.FrInverse.Qualified.ARM64.codeRegion base).Valid
  invAway : f.area.Disjoint (Crypto.Kzg.FrInverse.Qualified.ARM64.codeRegion base)
  code : (imageAt (powerAt base) .power).CodeLoaded cpu.mem
  multiply : (imageAt (powerAt base) .product).CodeLoaded cpu.mem
  exponentAligned : (exponent base).base.toNat % 8 = 0
  codeValid : (codeRegion (powerAt base)).Valid
  multiplyValid : (multiplyRegion (powerAt base)).Valid
  constantsValid : (constantsRegion (powerAt base)).Valid
  constantsAligned : (constantsRegion (powerAt base)).base.toNat % 8 = 0
  oneValid : (oneRegion (powerAt base)).Valid
  exponentValid : (exponent base).Valid
  readExponent : ∀ p, (exponent base).Contains p → cpu.mem.canRead p 1 = true
  readOne : ∀ p, (oneRegion (powerAt base)).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantsRegion (powerAt base)).Contains p → cpu.mem.canRead p 1 = true
  oneValue : readLimbs cpu.mem (oneRegion (powerAt base)).base = oneWords
  constantsValue : readLimbs cpu.mem (constantsRegion (powerAt base)).base = modulusWords
  inverseValue : cpu.mem.read64 ((constantsRegion (powerAt base)).base + 32#64) = BitVec.ofNat 64 negInverse
  codeAway : f.area.Disjoint (codeRegion (powerAt base))
  mulAway : f.area.Disjoint (multiplyRegion (powerAt base))
  poolAway : f.area.Disjoint (constantsRegion (powerAt base))
  oneAway : f.area.Disjoint (oneRegion (powerAt base))
  expAway : f.area.Disjoint (exponent base)
  literal : (ExponentWords.ofNat (readLimbs cpu.mem (exponent base).base).value).value = inverseExponent

structure Parameters (r : Request) (f : Stack) (base : Address) (cpu : State) : Prop where
  layout : Layout r f
  room : 192 ≤ f.child
  sp : cpu.sp = f.low
  ready : cpu.status = .Running
  stackAligned : cpu.spAligned = true
  savedAligned : (cpu.sp - 96#64) &&& 15#64 = 0#64
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  read : ∀ p, f.area.Contains p → cpu.mem.canRead p 1 = true
  write : ∀ p, f.area.Contains p → cpu.mem.canWrite p 1 = true
  pc : cpu.pc = base
  src : cpu.readReg64 .x0 = f.product.base
  dst : cpu.readReg64 .x1 = f.inverse.base

variable {r : Request} {f : Stack} {base : Address} {cpu : State}

theorem Constants.admit (c : Constants f base cpu) (h : Parameters r f base cpu) :
    Support r f base cpu := by
  have ex : exponentRegion (Crypto.Kzg.FrInverse.Qualified.ARM64.entered cpu) = exponent base := by
    unfold exponentRegion exponent
    rw [Crypto.Kzg.FrInverse.Qualified.ARM64.entered_exponent,h.pc]
  have first : baseRegion (Crypto.Kzg.FrInverse.Qualified.ARM64.entered cpu) = f.product := by
    have src := h.src
    change Region.mk (cpu.readReg64 .x0) 32 = _
    rw [src];rfl
  have last : resultRegion (Crypto.Kzg.FrInverse.Qualified.ARM64.entered cpu) = f.inverse := by
    unfold resultRegion
    rw [Crypto.Kzg.FrInverse.Qualified.ARM64.entered_result,h.dst]
    rfl
  refine {
    pc := h.pc
    code := c.invCode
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
      ready := h.ready
      pc := by rw [Crypto.Kzg.FrInverse.Qualified.ARM64.entered_pc,h.pc]
      code := c.code
      multiply := c.multiply
      stackAligned := h.stackAligned
      savedAligned := h.savedAligned
      returnAligned := h.returnAligned
      exponentAligned := by rw [ex]; exact c.exponentAligned
      codeValid := c.codeValid
      multiplyValid := c.multiplyValid
      constantsValid := c.constantsValid
      constantsAligned := c.constantsAligned
      oneValid := c.oneValid
      exponentValid := by rw [ex]; exact c.exponentValid
      readExponent := by rw [ex]; exact c.readExponent
      readOne := c.readOne
      readConstants := c.readConstants
      oneValue := c.oneValue
      constantsValue := c.constantsValue
      inverseValue := c.inverseValue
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

end Crypto.Kzg.BatchInverse.ARM64.Inversion
