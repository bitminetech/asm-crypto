import Proofs.BlsFastAggregateVerifyCached.ARMPublishEffect
import Proofs.BlsFastAggregateVerifyCached.ARMValidated
import Proofs.BlsFastAggregateVerifyCached.ARMHitPair
import Proofs.BlsFastAggregateVerifyCached.Outcome
import Proofs.BlsFastAggregateVerifyCached.ARMPlatform

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Publish (commit commit_effect)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)


structure Written (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : State) : Prop where
  pos : t.pc = base+524#64
  resident : Resident l msg fast a (n+1) left t
  entry : t.readReg64 .x28 = (l.table.slot i).base
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)

variable (v : Space l (stack a) msg dst) (hi : l.table.reads i)
  (z : Validated l msg base fast a n i j keys c point t)

include z in
theorem Validated.located : Publish.Located (l.table.single i) i t := ⟨z.entry,z.input⟩

include z v hi in
theorem Validated.committed (miss : ¬(c i).hit (keys i)) (access : Publish.Access (l.table.single i) i (stack a) t.mem) :
    Written l msg base fast a n i j keys c point (commit t) := by
  obtain ⟨h,m,p⟩ := commit_effect (v.writes hi) z.located z.resident.sp access
  have r := z.resident
  have data := z.stored v hi miss
  have keep := v.store_stack (m := memory t) hi false (BlsKeyValidatePoint.status (keys i))
  rw [z.status] at m
  change memory (commit t) = store false l.table i (stack a) (memory t) (BlsKeyValidatePoint.status (keys i)) at m
  rw [← m] at data keep
  have fixed := Publish.commit_platform t
  generalize commit t = state at *
  have intact (x : Address) (hit : (stackRegion (a.sp) 96).Contains x) :=
    keep x (show (stack a).full.Contains x from
      Stack.local_in v.room x (by
        have e : regionSlice (stack a).localFrame 288 96 = stackRegion (a.sp) 96 := by
          change regionSlice (stackRegion (a.sp) 384) 288 96 = _
          rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
          rfl
        rw [← e] at hit
        exact regionSlice_inside _ _ _ v.local_valid (by change 288+96 ≤ 384;decide) x hit))
  refine ⟨?_,?_,h.entry.trans z.entry,data⟩

  · rw [p,z.pc,BitVec.add_assoc];rfl
  · exact ⟨⟨h.keys.trans r.regs.key,h.index.trans r.regs.cursor,h.bound.trans r.regs.cache,
      h.cache.trans r.regs.message,h.signature.trans r.regs.signature,h.work.trans r.regs.work,
      h.output.trans r.regs.output,h.remaining.trans r.regs.remaining⟩,h.stack.trans r.sp,
      fun x hit => (intact x hit).trans (r.saved x hit),h.live.trans r.live,
      r.fixed.trans (.of_full fixed)⟩

#print axioms Validated.located
#print axioms Validated.committed

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
