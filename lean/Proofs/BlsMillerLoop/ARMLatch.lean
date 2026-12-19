import Proofs.BlsMillerLoop.ARMRoundBody

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def resumePC (i : Nat) : Nat := if i = 0 then 628 else 404

structure Latched (base : Word) (i : Nat) (s t : Arm64.State) : Prop where
  regs : Fixed s t
  idx : i ≠ 0 → Index (i-1) t
  pc : t.pc = base + BitVec.ofNat 64 (resumePC i)
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status

theorem previous (ne : i ≠ 0) : BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 (i-1) := by
  cases i
  · contradiction
  · rw [Nat.succ_sub_one,BitVec.ofNat_add,BitVec.add_sub_cancel]

def nextBit (s : Arm64.State) := runDecoded latch s
def latchEvents (s : Arm64.State) := decodedEvents latch s

theorem latch_checked : checkStraightLine program 620 [finishBit] = true ∧
    decodeAt program 624 = some (.bCond .GE (-220#64)) := by decide +kernel

theorem latch_effect (p : s.pc = base + 620#64) (idx : Index i s) (hi : i ≤ 62) :
    Latched base i s (nextBit s) := by
  have count : s.readReg64 .x24 = BitVec.ofNat 64 i := idx.idx
  have n := (congrArg BitVec.toNat count).trans (index_word hi)
  obtain ⟨v,pc⟩ := latch_control s (by rw [n];omega)
  have z : s.readReg64 .x24 = 0#64 ↔ i = 0 := by
    constructor
    · intro h;rw [h] at n;exact n.symm
    · intro h;rw [count,h]
  have next : (nextBit s).pc = base + BitVec.ofNat 64 (resumePC i) := by
    rw [nextBit,pc,p,BitVec.add_assoc]
    simp only [z]
    by_cases h : i = 0 <;> simp [resumePC,h]
  have param : (nextBit s).readReg64 .x23 = parameter := by
    let u := execute finishBit s
    change (if ConditionHolds .GE u.pstate then u.setPC (u.pc + (-220#64)) else u.advancePC).readReg64 .x23 = _
    split <;> exact idx.parameter
  refine ⟨?_,fun ne => ⟨v.trans (by rw [count,previous ne]),param⟩,next,?_,?_,?_⟩
  all_goals
    let u := execute finishBit s
    have shape : nextBit s = if ConditionHolds .GE u.pstate then u.setPC (u.pc + (-220#64))
        else u.advancePC := rfl
    rw [shape];split
    all_goals first | rfl | (constructor <;> rfl)

#print axioms previous
#print axioms latch_checked
#print axioms latch_effect

end Crypto.BlsMillerLoop.ARM64
