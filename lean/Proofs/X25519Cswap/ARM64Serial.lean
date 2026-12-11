import Proofs.X25519Cswap.ARM64Pair
import Proofs.X25519Cswap.Memory
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.X25519Cswap.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write)
open Crypto.Poly1305.ARM64 (Replay fragment_replay run_append)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame preservesRegisters)
open Crypto.Reference (x25519Cswap)

structure FieldAccess (s : Arm64.State) : Prop where
  layout : FieldRegions (s.readReg64 .x0) (s.readReg64 .x1)
  leftRead : ∀ p, (fieldRegion (s.readReg64 .x0)).Contains p → s.mem.canRead p 1 = true
  rightRead : ∀ p, (fieldRegion (s.readReg64 .x1)).Contains p → s.mem.canRead p 1 = true
  leftWrite : ∀ p, (fieldRegion (s.readReg64 .x0)).Contains p → s.mem.canWrite p 1 = true
  rightWrite : ∀ p, (fieldRegion (s.readReg64 .x1)).Contains p → s.mem.canWrite p 1 = true

private theorem paired_access (s : Arm64.State) (access : FieldAccess s) (start : Nat) (fit : start + 2 ≤ 4) :
    PairAccess s (BitVec.ofNat 64 (8 * start)) := by
  have fits (i : Fin 2) : 8 * start + 8 * i.val + 8 ≤ 32 := by have := i.isLt; omega
  constructor <;> intro i
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_read s.mem _ access.layout.leftValid access.leftRead _ 8 (fits i)
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_read s.mem _ access.layout.rightValid access.rightRead _ 8 (fits i)
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_write s.mem _ access.layout.leftValid access.leftWrite _ 8 (fits i)
  · simpa only [pairAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using
      caller_region_write s.mem _ access.layout.rightValid access.rightWrite _ 8 (fits i)

private theorem access_after_pair {s out : Arm64.State} {offset : Addr} {swap : Bool}
    (before : FieldAccess s) (changed : PairResult s offset swap out) : FieldAccess out := by
  constructor
  · rw [changed.left, changed.right]
    exact before.layout
  · intro p hit
    rw [changed.left] at hit
    rw [changed.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (before.leftRead p hit))
  · intro p hit
    rw [changed.right] at hit
    rw [changed.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (before.rightRead p hit))
  · intro p hit
    rw [changed.left] at hit
    simpa only [changed.memory, pairMemory, writeWords_canWrite] using before.leftWrite p hit
  · intro p hit
    rw [changed.right] at hit
    simpa only [changed.memory, pairMemory, writeWords_canWrite] using before.rightWrite p hit

def execute (s : Arm64.State) : Arm64.State := runDecoded code s

def referenceOutput (s : Arm64.State) (swap : Bool) :=
  x25519Cswap swap
    (fun i => memoryWord s.mem (s.readReg64 .x0) i.val)
    (fun i => memoryWord s.mem (s.readReg64 .x1) i.val)

structure SerialResult (s : Arm64.State) (swap : Bool) (out : Arm64.State) : Prop where
  status : out.readReg64 .x0 = 0
  returns : out.pc = s.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = s.sp
  registers : RegisterFrame nativeSaved s out
  left : ∀ i : Fin 4, memoryWord out.mem (s.readReg64 .x0) i.val = (referenceOutput s swap).1 i
  right : ∀ i : Fin 4, memoryWord out.mem (s.readReg64 .x1) i.val = (referenceOutput s swap).2 i
  frame : ∀ p, ¬(fieldRegion (s.readReg64 .x0)).Contains p → ¬(fieldRegion (s.readReg64 .x1)).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem pairMemory_exchange (s : Arm64.State) (start : Nat) (swap : Bool) :
    pairMemory s (BitVec.ofNat 64 (8 * start)) swap =
      exchangeSlice s.mem (wordOffset (s.readReg64 .x0) start) (wordOffset (s.readReg64 .x1) start) 2 swap := by cases swap <;> rfl

private theorem exchangePairs_words (mem : Arm64.Memory) {a b : Addr} (layout : FieldRegions a b)
    (swap : Bool) (i : Fin 4) :
    let first := exchangeSlice mem (wordOffset a 0) (wordOffset b 0) 2 swap
    let last := exchangeSlice first (wordOffset a 2) (wordOffset b 2) 2 swap
    memoryWord last a i.val = (if swap then memoryWord mem b i.val else memoryWord mem a i.val) ∧
    memoryWord last b i.val = (if swap then memoryWord mem a i.val else memoryWord mem b i.val) := by
  dsimp only
  constructor
  · rw [exchangeField_left _ layout swap 2 2 (by decide)]
    rw [exchangeField_left _ layout swap 0 2 (by decide), exchangeField_right _ layout swap 0 2 (by decide)]
    fin_cases i <;> cases swap <;> rfl
  · rw [exchangeField_right _ layout swap 2 2 (by decide)]
    rw [exchangeField_left _ layout swap 0 2 (by decide), exchangeField_right _ layout swap 0 2 (by decide)]
    fin_cases i <;> cases swap <;> rfl

private theorem ret_exec (s : Arm64.State) :
    runDecoded returnCode s = (s.writeReg64 .x0 0).setPC (s.readReg64 .lr) := rfl

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
theorem serial_result (s : Arm64.State) (swap : Bool) (access : FieldAccess s)
    (live : s.status = .Running) (mask : s.readReg64 .x2 = maskWord swap) :
    SerialResult s swap (execute s) := by
  let a := s.readReg64 .x0
  let b := s.readReg64 .x1
  let first := runDecoded (swapPair 0) s
  let second := runDecoded (swapPair 16) first
  have shape : execute s = (second.writeReg64 .x0 0).setPC (second.readReg64 .lr) := by
    unfold execute code
    rw [run_append, run_append, ret_exec]
  have firstEffect : PairResult s 0 swap first := swapPair_effect s 0 swap
    (paired_access s access 0 (by decide)) mask
  have secondEffect : PairResult first 16 swap second := swapPair_effect first 16 swap
    (paired_access first (access_after_pair access firstEffect) 2 (by decide)) (firstEffect.mask.trans mask)
  have saved : RegisterFrame nativeSaved s (execute s) := decoded_register_frame _ _ _ (by decide +kernel)
  have link : second.readReg64 .lr = s.readReg64 .lr := by
    have opened := decoded_register_frame nativeSaved (swapPair 0) s (by decide +kernel)
    have closed := decoded_register_frame nativeSaved (swapPair 16) first (by decide +kernel)
    exact ((opened.trans closed).regs (30#5) (by decide))
  have frontMem : first.mem = exchangeSlice s.mem (wordOffset a 0) (wordOffset b 0) 2 swap :=
    firstEffect.memory.trans (pairMemory_exchange s 0 swap)
  have finalMem : (execute s).mem = exchangeSlice first.mem (wordOffset a 2) (wordOffset b 2) 2 swap := by
    rw [shape]
    change second.mem = _
    have finalPair : pairMemory first 16 swap =
        exchangeSlice first.mem (wordOffset (first.readReg64 .x0) 2) (wordOffset (first.readReg64 .x1) 2) 2 swap :=
      pairMemory_exchange first 2 swap
    rw [secondEffect.memory, finalPair, firstEffect.left, firstEffect.right]
  refine ⟨?_, ?_, ?_, ?_, saved, ?_, ?_, ?_⟩
  · rw [shape]
    simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.Reg.x0, Arm64.RegFile.read, Arm64.RegFile.write]
  · rw [shape]
    exact link
  · rw [shape]
    exact secondEffect.status.trans (firstEffect.status.trans live)
  · rw [shape]
    exact secondEffect.stack.trans firstEffect.stack
  · intro i
    rw [finalMem, frontMem, (exchangePairs_words s.mem access.layout swap i).1]
    cases swap <;> rfl
  · intro i
    rw [finalMem, frontMem, (exchangePairs_words s.mem access.layout swap i).2]
    cases swap <;> rfl
  · intro p offA offB
    rw [finalMem, exchangeField_frame _ access.layout swap 2 2 (by decide) _ offA offB,
      frontMem, exchangeField_frame _ access.layout swap 0 2 (by decide) _ offA offB]

end Crypto.X25519Cswap.ARM64
