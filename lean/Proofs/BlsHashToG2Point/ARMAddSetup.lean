import Proofs.BlsHashToG2Point.Addition
import Proofs.BlsG2Add.ARMResources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.AddCall

open Crypto.BlsG2Add.ARM64
open Crypto.BlsG2Add (source projections generic x86DoubleDelta x86Calls riscvReturnFetchSuffix riscvInstructions)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Setup (l : Layout) (base : BitVec 64) (s : Arm64.State) : Prop where
  room : Room l (s.sp) 2048
  first : s.readReg64 .x0 = l.addr (.q 0)
  second : s.readReg64 .x1 = l.addr (.q 1)
  dst : s.readReg64 .x2 = l.addr .sum
  data : AddInputs l s.mem

  workRead : ∀ p, l.work.Contains p → s.mem.canRead p 1 = true
  workWrite : ∀ p, l.work.Contains p → s.mem.canWrite p 1 = true
  pc : s.pc = base
  live : s.status = .Running
  code : ImagesLoaded base s
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : (constantPool base).Valid
  squaredValid : (squaredPool base).Valid
  stackPool : (stackRegion s).Disjoint (constantPool base)
  stackSquared : (stackRegion s).Disjoint (squaredPool base)
  stackCode : ∀ image, (stackRegion s).Disjoint (imageRegion base image)
  workPool : l.work.Disjoint (constantPool base)
  workSquared : l.work.Disjoint (squaredPool base)
  workCode : ∀ image, l.work.Disjoint (imageRegion base image)
  readPool : ∀ p, (constantPool base).Contains p → s.mem.canRead p 1 = true
  readSquared : ∀ p, (squaredPool base).Contains p → s.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion s).Contains p → s.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion s).Contains p → s.mem.canWrite p 1 = true
  aligned : s.spAligned = true
  alignedReturn : (s.readReg64 .lr).toNat % 4 = 0
  modulusMatches : readWords s.mem (constantPool base).base = modulusWords
  inverseMatches : s.mem.read64 ((constantPool base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squaredMatches : pack (BlsFp2Mul.ARM64.readWords s.mem (squaredPool base).base 12) = BlsFpNeg.modulus * BlsFpNeg.modulus
  alignedBase : base.toNat % 8 = 0
  squarePoolValid : ∀ operation, (squarePool base operation).Valid
  stackSquarePool : ∀ operation, (stackRegion s).Disjoint (squarePool base operation)
  workSquarePool : ∀ operation, l.work.Disjoint (squarePool base operation)
  readSquarePool : ∀ operation p, (squarePool base operation).Contains p → s.mem.canRead p 1 = true
  squareModuli : ∀ operation, readWords s.mem (squarePool base operation).base = modulusWords
  squareInverse : s.mem.read64 ((squarePool base .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  stackOne : (stackRegion s).Disjoint (oneRegion base)
  workOne : l.work.Disjoint (oneRegion base)
  readOne : ∀ p, (oneRegion base).Contains p → s.mem.canRead p 1 = true
  oneMatches : (readWords s.mem (oneRegion base).base).value = 2^384 % modulus

variable {l : Layout} {base : BitVec 64} {s : Arm64.State}

theorem Setup.src (h : Setup l base s) :
    ∀ side, BlsG2Add.source (layout s) side = l.addr (.q (sideIndex side)) := by
  rintro (_|_)
  · exact h.first
  · exact h.second

theorem Setup.output (h : Setup l base s) : (layout s).destination = l.addr .sum := h.dst

noncomputable def invoke (h : Setup l base s) : Resources base where
  cpu := s
  pc := h.pc
  live := h.live
  code := h.code
  codeValid := h.codeValid
  poolValid := h.poolValid
  squaredValid := h.squaredValid
  stackValid := h.room.stack
  sourceValid := by intro b; rw [h.src]; exact h.room.valid.area _
  outputValid := by rw [h.output]; exact h.room.valid.area _
  disjoint := by intro b; rw [h.src,h.output]; exact h.room.valid.sum_input _
  stackSource := by intro b; rw [h.src]; exact h.room.area _
  stackOutput := by rw [h.output]; exact h.room.area _
  stackPool := h.stackPool
  stackSquared := h.stackSquared
  stackCode := h.stackCode
  outPool := by rw [h.output]; exact h.room.valid.area_outside (h.workPool) _
  outSquared := by rw [h.output]; exact h.room.valid.area_outside (h.workSquared) _
  outCode := by intro i; rw [h.output]; exact h.room.valid.area_outside (h.workCode i) _
  readSource := by intro b; rw [h.src]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
  readPool := h.readPool
  readSquared := h.readSquared
  readStack := h.readStack
  writeStack := h.writeStack
  writeOutput := by rw [h.output]; exact fun p hit => h.workWrite p (h.room.valid.inside _ _ hit)
  aligned := h.aligned
  alignedReturn := h.alignedReturn
  alignedSource := by intro b; rw [h.src]; exact h.room.valid.aligned _
  alignedOutput := by rw [h.output]; exact h.room.valid.aligned _
  canonical := h.data.ready h.src
  modulusMatches := h.modulusMatches
  inverseMatches := h.inverseMatches
  squaredMatches := h.squaredMatches
  alignedBase := h.alignedBase
  squarePoolValid := h.squarePoolValid
  stackSquarePool := h.stackSquarePool
  outSquarePool := by intro i; rw [h.output]; exact h.room.valid.area_outside (h.workSquarePool i) _
  readSquarePool := h.readSquarePool
  squareModuli := h.squareModuli
  squareInverse := h.squareInverse
  oneValid := h.oneValid
  stackOne := h.stackOne
  outOne := by rw [h.output]; exact h.room.valid.area_outside (h.workOne) _
  readOne := h.readOne
  oneMatches := h.oneMatches

#print axioms Setup.src
#print axioms Setup.output

end Crypto.BlsHashToG2Point.ARM64.AddCall
