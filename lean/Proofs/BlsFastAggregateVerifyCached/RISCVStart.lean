import Proofs.BlsFastAggregateVerifyCached.RISCVLaunch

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


open Crypto.BlsAggregateKeys (install)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice)
open EthLib.Cryptography.Bls (G1 Fp)

def seeded (a : CPU) := prepared (initial a)

variable (h : Launch l msg dst base a)
include h

theorem Launch.grants :
    CanRead (initial a) (base + 16896#64) ∧
    CanWrite (initial a) ((initial a).reg 2#5+0#64) ∧
    CanWrite (initial a) ((initial a).reg 2#5+48#64) ∧
    CanWrite (initial a) ((initial a).reg 2#5+96#64) := by
  have keep : Retained a.mem (initial a).mem := h.effect.access
  rw [h.stack_eq,← one_delta]
  exact ⟨fun i hi => retained_access keep _ (h.read i hi),fun i hi => retained_access keep _ (h.x i hi),
    fun i hi => retained_access keep _ (h.y i hi),fun i hi => retained_access keep _ (h.z i hi)⟩

variable (fit : l.fits) (more : l.table.indices ≠ [])
include fit more

theorem Launch.installed :
    memory (seeded a) = install (memory (initial a)) (stack a).body (oneAt base) := by
  rw [← h.stack_eq,one_delta]
  exact (prepare_effect (initial a) base (h.position fit more) h.room).1

theorem Launch.begin_sum {keys : KeyTable} {old : Cache} (e : l.table.Encoding keys old (memory a)) :
    SumState l (stack a) (memory a) keys old G1.zero (memory (seeded a)) := by
  rw [h.installed fit more]
  exact h.literal.seed h.entry.inputs e h.entry.before_clear h.post

theorem Launch.seed_position :
    (seeded a).pc = base + 166#64 :=
  (prepare_effect (initial a) base (h.position fit more) h.room).2.1

theorem Launch.seed_stack : (seeded a).reg 2#5 = (stack a).body :=
  (prepare_effect (initial a) base (h.position fit more) h.room).2.2.stack.trans h.stack_eq

theorem Launch.seed_saved : Unchanged (memory (start a)) (memory (seeded a))
    (stackRegion (a.reg 2#5) 112) := by
  have e : regionSlice (stack a).localFrame 288 112 = stackRegion (a.reg 2#5) 112 := by
    change regionSlice (stackRegion (a.reg 2#5) 400) 288 112 = _
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have loc := h.entry.inputs.installs (oneAt base) (memory (initial a))
  have sv := loc.saved h.entry.inputs (start := 288) (size := 112)
    (by change 288 + 112 ≤ 400;decide) (by decide)
  rw [e,← h.installed fit more] at sv
  exact fun p hp => (sv p hp).trans (h.entry.choose_saved p hp)

theorem Launch.init_path :
    Replay base (initial a) (initTrace (initial a)) (seeded a) :=
  RISCV64.init_path _ (h.position fit more) h.room
    (h.entry.image _ h.effect) (h.entry.code _ h.effect)
    h.grants.1 h.grants.2.1 h.grants.2.2.1 h.grants.2.2.2

#print axioms Launch.grants
#print axioms Launch.installed
#print axioms Launch.begin_sum
#print axioms Launch.seed_position
#print axioms Launch.seed_stack
#print axioms Launch.seed_saved
#print axioms Launch.init_path

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
