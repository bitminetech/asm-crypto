import Proofs.BlsHashToG2Point.Addition
import Proofs.BlsG2Add.RISCVOriginal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.AddCall

open Crypto.BlsG2Add.RISCV64
open Crypto.BlsG2Add (source projections generic x86DoubleDelta x86Calls riscvReturnFetchSuffix riscvInstructions)
open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure Setup (l : Layout) (base : BitVec 64) (s : CPU) : Prop where
  room : Room l (s.reg 2) 2064
  first : s.reg 10 = l.addr (.q 0)
  second : s.reg 11 = l.addr (.q 1)
  dst : s.reg 12 = l.addr .sum
  data : AddInputs l s.mem

  workRead : ∀ b, ReadWindow (l.area b) s.mem
  workWrite : ∀ b, WriteWindow (l.area b) s.mem
  pc : s.pc = base
  placed : Placed s s
  poolValid : (poolRegion s).Valid
  codeValid : ∀ r, (extent s r).Valid
  arithmeticValid : ∀ op, (arithmeticPool s op).Valid
  stackArithmetic : ∀ op, (stackRegion s).Disjoint (arithmeticPool s op)
  workArithmetic : ∀ op, l.work.Disjoint (arithmeticPool s op)
  readArithmetic : ∀ op, ReadWindow (arithmeticPool s op) s.mem
  arithmeticModulus : ∀ op, readWords s.mem (arithmeticPool s op).base = modulusWords
  stackPool : (stackRegion s).Disjoint (poolRegion s)
  stackCode : ∀ r, (stackRegion s).Disjoint (extent s r)
  workPool : l.work.Disjoint (poolRegion s)
  workCode : ∀ r, l.work.Disjoint (extent s r)
  readStack : ReadWindow (stackRegion s) s.mem
  readPool : ReadWindow (poolRegion s) s.mem
  writeStack : WriteWindow (stackRegion s) s.mem
  stackAligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  oneValid : (oneRegion s).Valid
  readOne : ReadWindow (oneRegion s) s.mem
  stackOne : (stackRegion s).Disjoint (oneRegion s)
  workOne : l.work.Disjoint (oneRegion s)
  oneMatches : (readWords s.mem (oneRegion s).base).value = 2^384%modulus
  modulusMatches : readWords s.mem (poolRegion s).base = modulusWords
  inverseMatches : s.mem.read64 ((poolRegion s).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    s.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

variable {l : Layout} {base : BitVec 64} {s : CPU}

theorem Setup.src (h : Setup l base s) :
    ∀ side, BlsG2Add.source (layout s) side = l.addr (.q (sideIndex side)) := by
  rintro (_|_)
  · exact h.first
  · exact h.second

theorem Setup.output (h : Setup l base s) : (layout s).destination = l.addr .sum := h.dst

noncomputable def invoke (h : Setup l base s) : Caller base where
  cpu := s
  pc := h.pc
  placed := h.placed
  sourceValid := by intro b; rw [h.src]; exact h.room.valid.area _
  outputValid := by rw [h.output]; exact h.room.valid.area _
  stackValid := h.room.stack
  poolValid := h.poolValid
  codeValid := h.codeValid
  arithmeticValid := h.arithmeticValid
  stackArithmetic := h.stackArithmetic
  outArithmetic := by intro i; rw [h.output]; exact h.room.valid.area_outside (h.workArithmetic i) _
  readArithmetic := h.readArithmetic
  arithmeticModulus := h.arithmeticModulus
  stackSource := by intro b; rw [h.src]; exact h.room.area _
  stackOutput := by rw [h.output]; exact h.room.area _
  stackPool := h.stackPool
  stackCode := h.stackCode
  outPool := by rw [h.output]; exact h.room.valid.area_outside (h.workPool) _
  outCode := by intro i; rw [h.output]; exact h.room.valid.area_outside (h.workCode i) _
  disjoint := by intro b; rw [h.src,h.output]; exact h.room.valid.sum_input _
  readSource := by intro b; rw [h.src]; exact h.workRead _
  readStack := h.readStack
  readPool := h.readPool
  writeStack := h.writeStack
  writeOutput := by rw [h.output]; exact h.workWrite _
  stackAligned := h.stackAligned
  returnAligned := h.returnAligned
  sourceAligned := by intro b; rw [h.src]; exact h.room.valid.aligned _
  outputAligned := by rw [h.output]; exact h.room.valid.aligned _
  canonical := h.data.ready h.src
  oneValid := h.oneValid
  readOne := h.readOne
  stackOne := h.stackOne
  outOne := by rw [h.output]; exact h.room.valid.area_outside (h.workOne) _
  oneMatches := h.oneMatches
  modulusMatches := h.modulusMatches
  inverseMatches := h.inverseMatches
  fetchSuffix := h.fetchSuffix

#print axioms Setup.src
#print axioms Setup.output

end Crypto.BlsHashToG2Point.RISCV64.AddCall
