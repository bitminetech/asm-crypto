import Proofs.BlsFastAggregateVerifyCached.RISCVPublishEffect
import Proofs.BlsFastAggregateVerifyCached.RISCVValidated
import Proofs.BlsFastAggregateVerifyCached.RISCVHitPair
import Proofs.BlsFastAggregateVerifyCached.Outcome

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

open Publish (commit commit_effect)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)


variable (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (z : Validated l msg base a n i j keys c point t)

include z in
theorem Validated.located : Publish.Located (l.table.single i) i t := ⟨z.entry,z.input⟩

include z v hi in
theorem Validated.committed (miss : ¬(c i).hit (keys i)) :
    Resolved l msg base a n i j keys c point (commit t) := by
  obtain ⟨h,m,p⟩ := commit_effect (v.writes hi) z.located z.resident.sp
  have r := z.resident
  have data := z.stored v hi miss
  have keep := v.store_stack (m := memory t) hi true (BlsKeyValidatePoint.status (keys i))
  rw [z.status] at m
  change memory (commit t) = store true l.table i (stack a) (memory t) (BlsKeyValidatePoint.status (keys i)) at m
  rw [← m] at data keep

  generalize commit t = state at *
  have intact (x : Address) (hit : (stackRegion (a.reg 2#5) 112).Contains x) :=
    keep x (show (stack a).full.Contains x from
      Stack.local_in v.room x (by
        have e : regionSlice (stack a).localFrame 288 112 = stackRegion (a.reg 2#5) 112 := by
          change regionSlice (stackRegion (a.reg 2#5) 400) 288 112 = _
          rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
          rfl
        rw [← e] at hit
        exact regionSlice_inside _ _ _ v.local_valid (by change 288+112 ≤ 400;decide) x hit))
  refine ⟨?_,?_,h.entry.trans z.entry,data⟩

  · simp only [p,z.pc,z.status,validation_ok]
    cases keyRejected keys i <;> simp [BitVec.add_assoc]

  · exact ⟨⟨h.keys.trans r.regs.key,h.index.trans r.regs.cursor,h.cache.trans r.regs.cache,
      h.bound.trans r.regs.message,h.signature.trans r.regs.signature,h.work.trans r.regs.work,
      h.output.trans r.regs.output,h.remaining.trans r.regs.remaining⟩,h.stack.trans r.sp,
      fun x hit => (intact x hit).trans (r.saved x hit),
      ⟨h.gp.trans r.fixed.gp,h.tp.trans r.fixed.tp⟩⟩

#print axioms Validated.located
#print axioms Validated.committed

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
