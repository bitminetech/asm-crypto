import Proofs.BlsFastAggregateVerifyCached.RISCVRegisters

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


open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (G1 Fp)

structure Resident (l : Layout) (msg : Input l.hash l.msg) (a : CPU)
    (n left : Nat) (s : CPU) : Prop where
  regs : LoopRegs l msg n left s
  sp : s.reg 2#5 = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stackRegion (a.reg 2#5) 112)

  fixed : BlsXmd.RISCV64.Plain a s

structure LoopTop (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (keys : KeyTable) (n : Nat) (rest : List Nat)
    (p : G1 Fp) (c : Cache) (s : CPU) : Prop where
  progress : l.table.indices.drop n = rest
  length : n + rest.length = l.table.indices.length
  pc : s.pc = base + 166#64
  current : Resident l msg a n rest.length s
  data : SumState l (stack a) (memory a) keys c p (memory s)

variable (h : Launch l msg dst base a) (fit : l.fits) (more : l.table.indices ≠ [])
include h fit more

theorem Launch.fixed : BlsXmd.RISCV64.Plain a (seeded a) := by
  have g : BlsXmd.RISCV64.Plain (checked a) (initial a) := chosen_fixed _
  have w := (prepare_effect (initial a) base (h.position fit more) h.room).2.2
  exact ⟨w.gp.trans (g.gp.trans h.entry.fixed.gp),w.tp.trans (g.tp.trans h.entry.fixed.tp)⟩

theorem Launch.resident :
    Resident l msg a 0 l.table.indices.length (seeded a) := by
  refine ⟨h.loop_regs fit more,h.seed_stack fit more,h.seed_saved fit more,h.fixed fit more⟩

theorem Launch.top {keys : KeyTable} {c : Cache}
    (e : l.table.Encoding keys c (memory a)) :
    LoopTop l msg base a keys 0 l.table.indices G1.zero c (seeded a) :=
  ⟨rfl,Nat.zero_add _,h.seed_position fit more,h.resident fit more,h.begin_sum fit more e⟩

#print axioms Launch.fixed
#print axioms Launch.resident
#print axioms Launch.top

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
