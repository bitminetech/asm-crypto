import Proofs.BlsFastAggregateVerifyCached.RISCVLatch
import Proofs.BlsFastAggregateVerifyCached.LatchTarget

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

inductive Finished (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a : CPU) (keys : KeyTable) :
    Option (G1 Fp) → Cache → CPU → Prop where
  | reject {n j c p} {t : CPU} (pc : t.pc = base+428#64)
      (current : Resident l msg a n j t)
      (data : SumState l (stack a) (memory a) keys c p (memory t)) : Finished l msg base a keys none c t
  | sum {n c p} {t : CPU} (pc : t.pc = base+386#64)
      (current : Resident l msg a n 0 t)
      (data : SumState l (stack a) (memory a) keys c p (memory t)) : Finished l msg base a keys (some p) c t

def Following (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a : CPU) (keys : KeyTable) (n : Nat) (tail : List Nat)
    (p : G1 Fp) (c : Cache) (t : CPU) : Prop :=
  match tail with
  | [] => Finished l msg base a keys (some p) c t
  | i :: rest => LoopTop l msg base a keys n (i::rest) p c t

abbrev RoundAccess := ShiftAccess

variable (r : Resident l msg a n (j+1) t)

include r in
theorem Resident.remaining : Shift.remaining t = BitVec.ofNat 64 j := by
  rw [Shift.remaining,r.regs.remaining,subtract_one]

include r in
theorem Resident.latch : Resident l msg a n j (latched t) := by
  have g := r.regs
  have regs : LoopRegs l msg n j (latched t) := by
    have count := r.remaining
    cases g
    constructor <;> simp_all (config := {decide := true}) [latched,CPU.reg,CPU.put]
  exact ⟨regs,by simpa [latched,CPU.reg,CPU.put] using r.sp,r.saved,r.fixed.trans ⟨by simp [latched,CPU.reg,CPU.put],by simp [latched,CPU.reg,CPU.put]⟩⟩

variable (h : RoundAccess l msg dst base a)
  (z : Moved l msg base a n (tail.length+1) keys c point t)
  (progress : l.table.indices.drop n = tail)
  (length : n + tail.length = l.table.indices.length)

include z h length in
theorem Moved.branch : (latched t).pc =
    if tail = [] then base+386#64 else base+166#64 := by
  change t.pc + (if Shift.remaining t = 0#64 then 6#64 else -214#64) = _
  rw [z.resident.remaining,z.pc]
  exact latch_target h.entry.inputs.valid.table length _ _ _ _ _ _ rfl rfl

include z h length progress in
theorem Moved.follow : Following l msg base a keys n tail point c (latched t) := by
  have pc := z.branch h length
  have res := z.resident.latch
  have data := z.data
  cases tail with
  | nil => exact Finished.sum (by simpa using pc) res data
  | cons i rest =>
    exact (show LoopTop l msg base a keys n (i::rest) point c (latched t) from
      ⟨progress,length,by simpa using pc,res,data⟩)

#print axioms Resident.remaining
#print axioms Resident.latch
#print axioms Moved.branch
#print axioms Moved.follow

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
