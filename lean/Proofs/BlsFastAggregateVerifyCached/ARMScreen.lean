import Proofs.BlsFastAggregateVerifyCached.ARMVisit
import Proofs.BlsFastAggregateVerifyCached.ARMTest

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

structure Screened (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (keys : KeyTable)
    (n : Nat) (c : Cache) (p : G1 Fp) (t : State) : Prop where
  pc : t.pc = if p.isInfinity then base+664#64 else base+640#64
  resident : Resident l msg fast a n 0 t
  data : SumState l (stack a) (memory a) keys c p (memory t)

theorem screen (pc : s.pc = base+588#64)
    (r : Resident l msg fast a n 0 s) (data : SumState l (stack a) (memory a) keys c point (memory s))
    (z : Scan.Result s t) : Screened l msg base fast a keys n c point t := by
  have mem : memory t = memory s := by rw [memory,memory,z.mem]
  have site := z.pc
  rw [pc,r.sp] at site
  have inf := data.infinity
  unfold memory at inf
  rw [inf] at site
  have branch : t.pc = if point.isInfinity then base+664#64 else base+640#64 := by
    rw [site,BitVec.add_assoc]
    split <;> rfl
  obtain ⟨skey,scursor,scache,smessage,ssignature,swork,soutput,sremaining,splatform,svectors,sfpsr,sthreadPointer⟩ := z.stable
  refine ⟨branch,⟨?_,z.sp.trans r.sp,?_,z.status.trans r.live,r.fixed.trans ?_⟩,?_⟩
  · exact ⟨skey.trans r.regs.key,
      scursor.trans r.regs.cursor,
      scache.trans r.regs.cache,
      smessage.trans r.regs.message,
      ssignature.trans r.regs.signature,
      swork.trans r.regs.work,
      soutput.trans r.regs.output,
      sremaining.trans r.regs.remaining⟩
  · rw [mem]; exact r.saved
  · exact ⟨splatform,BlsXmd.ARM64.vector_registers svectors,fun _ => svectors,sfpsr,sthreadPointer⟩
  · rw [mem]; exact data

#print axioms screen

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
