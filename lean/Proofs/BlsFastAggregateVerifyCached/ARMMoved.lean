import Proofs.BlsFastAggregateVerifyCached.ARMShiftReplay
import Proofs.BlsFastAggregateVerifyCached.ARMPublishPair
import Proofs.BlsFastAggregateVerifyCached.InstallSum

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

open Shift
variable {q : G1 Fp}
structure Moved (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : State) : Prop where
  pc : t.pc = base+580#64
  resident : Resident l msg fast a n left t
  data : SumState l (stack a) (memory a) keys c p (memory t)

structure ShiftAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop
    extends WriteAccess l msg dst base a where
  sumRead : ∀ i : Fin 18, a.mem.canRead ((temporary (stack a)).base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  sumWrite : ∀ i : Fin 18, a.mem.canWrite ((stack a).body + BitVec.ofNat 64 (8 * i.val)) 8 = true

variable (h : ShiftAccess l msg dst base a) (v : Space l (stack a) msg dst)
  (z : Added l msg base fast a n i j keys c point q t)

open Crypto.BlsAggregateKeys.ARM64 (copied Copied copy_prefix pairSource pairTarget Copying)

include h v z in
theorem Added.copying : Copying (moving t) := by
  obtain ⟨src,dst,num,_pc,_,mem,_⟩ := vector_start t
  have dest : pairTarget (moving t) = (stack a).body := dst.trans z.resident.sp
  have source : pairSource (moving t) = (temporary (stack a)).base := src.trans (congrArg (·+144#64) z.resident.sp)
  have read : ∀ i : Fin 18, (moving t).mem.canRead (pairSource (moving t) + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [source,moving,mem]
    exact fun i => z.data.effect.access.reads _ _ (h.sumRead i)
  have write : ∀ i : Fin 18, (moving t).mem.canWrite (pairTarget (moving t) + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [dest,moving,mem]
    exact fun i => (retained_write_all z.data.effect.access _ _).trans (h.sumWrite i)
  exact ⟨copy_prefix _ num (by rw [dest];exact v.acc) (by rw [source];exact v.temp.1)
    (.inr (by rw [dest,source];exact v.acc_temp)) read write,read,write⟩

include h v z in
theorem Added.shift : Moved l msg base fast a (n+1) j keys (updated keys c i) (G1.add point q) (Shift.moved t) := by
  obtain ⟨src,dest,_,site,sp,mem,ok,_⟩ := vector_start t
  have proof := z.copying h v
  have last := proof.proved 9 le_rfl
  have write : memory (moved t) = installSum (stack a) (memory t) := by
    change (moved t).mem = _
    rw [moved,last.memory,moving,src,dest,mem,z.resident.sp]
    rfl
  have saved := v.sum_saved (memory t) (off := 288) (len := 96) (by decide) rfl
  rw [← write] at saved
  obtain ⟨skey,scursor,scache,smessage,ssignature,swork,soutput,sremaining,splatform,svectors,sfpsr,sthreadPointer⟩ := copy_stable t proof 9 le_rfl
  have r := z.resident
  refine ⟨?_,⟨?_,last.stack.trans (sp.trans r.sp),fun p hit => (saved p hit).trans (r.saved p hit),
    last.live.trans (ok.trans r.live),r.fixed.trans ?_⟩,?_⟩
  · rw [moved,last.pc,if_pos rfl,moving,site,z.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · exact ⟨skey.trans r.regs.key,
      scursor.trans r.regs.cursor,
      scache.trans r.regs.cache,
      smessage.trans r.regs.message,
      ssignature.trans r.regs.signature,
      swork.trans r.regs.work,
      soutput.trans r.regs.output,
      sremaining.trans r.regs.remaining⟩
  · exact ⟨splatform,BlsXmd.ARM64.vector_registers svectors,fun _ => svectors,sfpsr,sthreadPointer⟩
  · rw [write]
    exact z.data.install v z.result

#print axioms Added.copying
#print axioms Added.shift

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
