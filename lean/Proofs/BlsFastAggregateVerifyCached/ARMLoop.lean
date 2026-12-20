import Proofs.BlsFastAggregateVerifyCached.ARMRegisters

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


open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (G1 Fp)
variable {fast : Bool}

structure Resident (l : Layout) (msg : Input l.hash l.msg) (fast : Bool) (a : State)
    (n left : Nat) (s : State) : Prop where
  regs : LoopRegs l msg n left s
  sp : s.sp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stackRegion (a.sp) 96)

  live : s.status = .Running
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a s

structure LoopTop (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (keys : KeyTable) (n : Nat) (rest : List Nat)
    (p : G1 Fp) (c : Cache) (s : State) : Prop where
  progress : l.table.indices.drop n = rest
  length : n + rest.length = l.table.indices.length
  pc : s.pc = base + 184#64
  current : Resident l msg fast a n rest.length s
  data : SumState l (stack a) (memory a) keys c p (memory s)

variable (h : Launch l msg dst base a) (fit : l.fits) (more : l.table.indices ≠ [])
include h fit more

theorem Launch.fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a (seeded a) := by
  have f : BlsCoreVerify.ARM64.Stages.Fixed fast a (initial a) :=
    h.entry.fixed.trans (chosen_fixed _)
  have reg := prepared_registers (initial a) (h.init_grants fit more)
  exact f.trans ⟨reg.regs 18 (by decide),BlsXmd.ARM64.vector_registers reg.vectors,
    fun _ => reg.vectors,reg.fpsr,reg.threadPointer⟩

theorem Launch.resident :
    Resident l msg fast a 0 l.table.indices.length (seeded a) := by
  refine ⟨h.loop_regs fit more,h.seed_stack fit more,h.seed_saved fit more,?_,h.fixed fit more⟩
  exact (prepare_effect (initial a) base (h.position fit more) h.room
    h.grants.1 h.grants.2.1 h.grants.2.2).2.2.2.1.trans h.live

theorem Launch.top {keys : KeyTable} {c : Cache}
    (e : l.table.Encoding keys c (memory a)) :
    LoopTop l msg base fast a keys 0 l.table.indices G1.zero c (seeded a) :=
  ⟨rfl,Nat.zero_add _,h.seed_position fit more,h.resident fit more,h.begin_sum fit more e⟩

#print axioms Launch.fixed
#print axioms Launch.resident
#print axioms Launch.top

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
