import Proofs.BlsMillerLoop.RISCVRoundBody

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def resumePC (i : Nat) : Nat := if i = 0 then 354 else 200

structure Latched (base : Word) (i : Nat) (s t : Crypto.RISCV64.CPU) : Prop where
  regs : Fixed s t
  idx : i ≠ 0 → Index (i-1) t
  pc : t.pc = base + BitVec.ofNat 64 (resumePC i)
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem


theorem previous (ne : i ≠ 0) : BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 (i-1) := by
  cases i
  · contradiction
  · rw [Nat.succ_sub_one,BitVec.ofNat_add,BitVec.add_sub_cancel]

def lower : Op := scalar (.addi 22 22 (-1#64)) 2
def stop : Op := .branchNegative 22 6
def repeatBit : Op := scalar (.jump (-152#64)) 2
def lowerBits (s : CPU) := execute [lower,stop] s
def nextBit (i : Nat) (s : CPU) := if i = 0 then lowerBits s else repeatBit.step (lowerBits s)
def latchEvents (i : Nat) (s : CPU) :=
  observations [lower,stop] s ++ if i = 0 then [] else [repeatBit.accesses (lowerBits s)]

theorem latch_checked : checkFragment 346 [lower,stop] = true ∧
    checkFragment 352 [repeatBit] = true := by decide +kernel

private theorem latch_sign :
    ∀ i : Fin 64, decide ((BitVec.ofNat 64 i.val - 1#64).toInt < 0) = decide (i.val = 0) := by
  decide +kernel

theorem lower_shape (idx : Index i s) (hi : i ≤ 62) :
    lowerBits s = {((s.advance 2).put 22 (BitVec.ofNat 64 i - 1#64)) with
      pc := s.pc + if i = 0 then 8#64 else 6#64} := by
  let u := (s.advance 2).put 22 (BitVec.ofNat 64 i - 1#64)
  have put : lower.step s = u := by
    have count : s.reg 22#5 = BitVec.ofNat 64 i := idx.idx
    simp [lower,scalar_step,Instruction.step,u,count,BitVec.sub_eq_add_neg]
  have sign : (u.reg 22).toInt < 0 ↔ i = 0 := by
    have h := latch_sign ⟨i,by omega⟩
    simpa [u,CPU.reg,CPU.put] using h
  change stop.step (lower.step s) = _
  rw [put]
  change (if (u.reg 22).toInt < 0 then {u with pc := u.pc + 6#64} else u.advance 4) = _
  simp only [sign]
  by_cases h : i = 0 <;> simp [u,CPU.advance,CPU.put,h,BitVec.add_assoc]

theorem latch_effect (p : s.pc = start.pc + 346#64) (idx : Index i s) (hi : i ≤ 62) :
    Latched start.pc i s (nextBit i s) := by
  by_cases h : i = 0
  all_goals
    rw [nextBit,lower_shape idx hi]
    refine ⟨?_,fun ne => ⟨?_,?_⟩,?_,?_,?_⟩
    all_goals first | contradiction | apply Fixed.mk | skip
    all_goals simp (config := {decide := true}) [repeatBit,scalar_step,Instruction.step,h,CPU.advance,
      CPU.put,CPU.reg,p,BitVec.add_assoc,resumePC,← idx.parameter]
    all_goals exact previous h

#print axioms previous
#print axioms latch_checked
#print axioms lower_shape
#print axioms latch_effect

end Crypto.BlsMillerLoop.RISCV64
