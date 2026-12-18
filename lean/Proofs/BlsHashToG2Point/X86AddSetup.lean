import Proofs.BlsHashToG2Point.Addition
import Proofs.BlsG2Add.X86Resources

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.AddCall

open Crypto.BlsG2Add.X86_64
open Crypto.BlsG2Add (source projections generic x86DoubleDelta x86Calls riscvReturnFetchSuffix riscvInstructions)
open X86 Crypto.Baseline
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

structure Setup (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) : Prop where
  room : Room l (s.regs.get .rsp) 1976
  first : s.regs.get .rdi = l.addr (.q 0)
  second : s.regs.get .rsi = l.addr (.q 1)
  dst : s.regs.get .rdx = l.addr .sum
  data : AddInputs l (byteView s.mem)

  workRead : CanRead l.work auth
  workWrite : CanWrite l.work auth
  pc : s.rip = base
  live : s.ms = none
  code : ∀ r : BlsG2Add.X86_64.Image, loaded r.bytes (r.addr s) s
  codeExtent : ∀ r, (imageRegion s r).Valid
  executeCode : ∀ r : BlsG2Add.X86_64.Image, ∀ i < byteLength r.bytes,
    canonical (r.addr s + BitVec.ofNat 64 i) = true ∧ auth.executable (r.addr s + BitVec.ofNat 64 i)
  poolValid : (poolRegion base).Valid
  linkValid : (linkRegion s).Valid
  arithmeticValid : ∀ op, (arithmeticPool base op).Valid
  stackArithmetic : ∀ op, (stackRegion s).Disjoint (arithmeticPool base op)
  workArithmetic : ∀ op, l.work.Disjoint (arithmeticPool base op)
  readArithmetic : ∀ op, CanRead (arithmeticPool base op) auth
  arithmeticModulus : ∀ op, readWords (byteView s.mem) (arithmeticPool base op).base = modulusWords
  stackLink : (stackRegion s).Disjoint (linkRegion s)
  stackPool : (stackRegion s).Disjoint (poolRegion base)
  stackCode : ∀ r, (stackRegion s).Disjoint (imageRegion s r)
  workLink : l.work.Disjoint (linkRegion s)
  workPool : l.work.Disjoint (poolRegion base)
  workCode : ∀ r, l.work.Disjoint (imageRegion s r)
  readStack : CanRead (stackRegion s) auth
  readPool : CanRead (poolRegion base) auth
  readLink : CanRead (linkRegion s) auth
  writeStack : CanWrite (stackRegion s) auth
  alignedStack : (s.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (s.mem.readSize .q (linkRegion s).base) = true
  calleeCanonical : ∀ stage ∈ projections ++ generic, canonical (calleeAddress base stage) = true
  doubleCanonical : canonical (base + BitVec.ofInt 64 x86DoubleDelta) = true
  doubleReturnCanonical : canonical (base+1260#64) = true
  resumeCanonical : ∀ offset ∈ x86Calls, canonical (resume base offset) = true
  modulusMatches : readWords (byteView s.mem) (poolRegion base).base = modulusWords
  inverseMatches : s.mem.readSize .q ((poolRegion base).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  readOne : CanRead (oneRegion base) auth
  stackOne : (stackRegion s).Disjoint (oneRegion base)
  workOne : l.work.Disjoint (oneRegion base)
  oneMatches : (readWords (byteView s.mem) (oneRegion base).base).value = 2^384%modulus

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s : Cpu}

theorem Setup.src (h : Setup l base auth s) :
    ∀ side, BlsG2Add.source (layout s) side = l.addr (.q (sideIndex side)) := by
  rintro (_|_)
  · exact h.first
  · exact h.second

theorem Setup.output (h : Setup l base auth s) : (layout s).destination = l.addr .sum := h.dst

noncomputable def invoke (h : Setup l base auth s) : Resources base where
  cpu := s
  authority := auth
  pc := h.pc
  live := h.live
  code := h.code
  codeExtent := h.codeExtent
  executeCode := h.executeCode
  sourceValid := by intro b; rw [h.src]; exact h.room.valid.area _
  outputValid := by rw [h.output]; exact h.room.valid.area _
  stackValid := h.room.stack
  poolValid := h.poolValid
  linkValid := h.linkValid
  arithmeticValid := h.arithmeticValid
  stackArithmetic := h.stackArithmetic
  outArithmetic := by intro i; rw [h.output]; exact h.room.valid.area_outside (h.workArithmetic i) _
  readArithmetic := h.readArithmetic
  arithmeticModulus := h.arithmeticModulus
  stackSource := by intro b; rw [h.src]; exact h.room.area _
  stackOutput := by rw [h.output]; exact h.room.area _
  stackLink := h.stackLink
  stackPool := h.stackPool
  stackCode := h.stackCode
  outLink := by rw [h.output]; exact h.room.valid.area_outside (h.workLink) _
  outPool := by rw [h.output]; exact h.room.valid.area_outside (h.workPool) _
  outCode := by intro i; rw [h.output]; exact h.room.valid.area_outside (h.workCode i) _
  disjoint := by intro b; rw [h.src,h.output]; exact h.room.valid.sum_input _
  readSource := by intro b; rw [h.src]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
  readStack := h.readStack
  readPool := h.readPool
  readLink := h.readLink
  writeStack := h.writeStack
  writeOutput := by rw [h.output]; exact fun p hit => h.workWrite p (h.room.valid.inside _ _ hit)
  alignedSource := by intro b; rw [h.src]; exact h.room.valid.aligned _
  alignedOutput := by rw [h.output]; exact h.room.valid.aligned _
  alignedStack := h.alignedStack
  returnCanonical := h.returnCanonical
  calleeCanonical := h.calleeCanonical
  doubleCanonical := h.doubleCanonical
  doubleReturnCanonical := h.doubleReturnCanonical
  resumeCanonical := h.resumeCanonical
  canonicalInput := h.data.ready h.src
  modulusMatches := h.modulusMatches
  inverseMatches := h.inverseMatches
  oneValid := h.oneValid
  readOne := h.readOne
  stackOne := h.stackOne
  outOne := by rw [h.output]; exact h.room.valid.area_outside (h.workOne) _
  oneMatches := h.oneMatches

#print axioms Setup.src
#print axioms Setup.output

end Crypto.BlsHashToG2Point.X86_64.AddCall
