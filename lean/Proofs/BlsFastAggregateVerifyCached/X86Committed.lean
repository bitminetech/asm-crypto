import Proofs.BlsFastAggregateVerifyCached.X86PublishEffect
import Proofs.BlsFastAggregateVerifyCached.X86Validated
import Proofs.BlsFastAggregateVerifyCached.X86HitPair
import Proofs.BlsFastAggregateVerifyCached.Outcome

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Publish (commit commit_effect)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)


variable (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (z : Validated l msg base a n i j keys c point t)

include z in
theorem Validated.located : Publish.Located (l.table.single i) i t := ⟨z.entry,z.input⟩

include z v hi in
theorem Validated.committed (miss : ¬(c i).hit (keys i))
    (bad : canonical (base+849#64) = true) (reject : canonical (base+1006#64) = true)
    (done : canonical (base+861#64) = true)
    {e} (path : LinkedReplay (profileWrapperFamily fast base) auth t e (commit t)) :
    Resolved l msg base a n i j keys c point (commit t) := by
  obtain ⟨h,m,p⟩ := commit_effect (v.writes hi) z.located z.resident.sp z.resident.live
    (by rw [z.pc,BitVec.add_assoc];exact bad) (by rw [z.pc,BitVec.add_assoc];exact reject)
    (by rw [z.pc,BitVec.add_assoc];exact done)
  have r := z.resident
  have data := z.stored v hi miss
  have keep := v.store_stack (m := memory t) hi true (BlsKeyValidatePoint.status (keys i))
  rw [z.status] at m
  change memory (commit t) = store true l.table i (stack a) (memory t) (BlsKeyValidatePoint.status (keys i)) at m
  rw [← m] at data keep

  generalize commit t = state at *
  have intact (x : Address) (hit : (stackRegion (a.regs.get .rsp) 48).Contains x) :=
    keep x (show (stack a).full.Contains x from
      Stack.local_in v.room x (by
        have e : regionSlice (stack a).localFrame 328 48 = stackRegion (a.regs.get .rsp) 48 := by
          change regionSlice (stackRegion (a.regs.get .rsp) 376) 328 48 = _
          rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
          rfl
        rw [← e] at hit
        exact regionSlice_inside _ _ _ v.local_valid (by change 328+48 ≤ 376;decide) x hit))
  refine ⟨?_,?_,h.entry.trans z.entry,data⟩

  · simp only [p,z.pc,z.status,validation_ok]
    cases keyRejected keys i <;> simp [BitVec.add_assoc]

  · have spills : Unchanged (memory t) (memory state) (regionSlice (stack a).localFrame 288 32) :=
      fun x hx => keep x (Stack.local_in v.room x (regionSlice_inside _ _ _ v.local_valid
        (by change 288+32 ≤ 376;decide) x hx))
    exact ⟨⟨h.keys.trans r.regs.key,h.index.trans r.regs.cursor,h.cache.trans r.regs.cache,
      h.bound.trans r.regs.work⟩,h.stack.trans r.sp,fun x hit => (intact x hit).trans (r.saved x hit),
      h.live.trans r.live,r.spills.kept spills v,(congrArg (fun x => x.2.2.2.2.2) path.keeps_platform).trans r.direction⟩

#print axioms Validated.located
#print axioms Validated.committed

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
