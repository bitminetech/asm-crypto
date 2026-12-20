import Proofs.BlsFastAggregateVerifyCached.ARMLaunch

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


open Crypto.BlsAggregateKeys (install)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice)
open EthLib.Cryptography.Bls (G1 Fp)

open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def seeded (a : State) := prepared (initial a)

variable (h : Launch l msg dst base a)
include h

theorem Launch.grants :
    WordGrants (initial a).mem (base + 18736#64) (initial a).sp 6 ∧
    WordGrants (initial a).mem (base + 18736#64) ((initial a).sp+48#64) 6 ∧
    (∀ i : Fin 6, (initial a).mem.canWrite
      ((initial a).sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) := by
  have keep : Retained a.mem (initial a).mem := h.effect.access
  rw [h.stack_eq,← one_delta]
  refine ⟨?_,?_,fun i => ?_⟩
  · exact fun i hi => ⟨keep.reads _ _ (h.x i hi).1,by rw [retained_write_all keep];exact (h.x i hi).2⟩
  · exact fun i hi => ⟨keep.reads _ _ (h.y i hi).1,by rw [retained_write_all keep];exact (h.y i hi).2⟩
  · rw [retained_write_all keep];exact h.z i

variable (fit : l.fits) (more : l.table.indices ≠ [])
include fit more

theorem Launch.installed :
    memory (seeded a) = install (memory (initial a)) (stack a).body (oneAt base) := by
  rw [← h.stack_eq,one_delta]
  exact (prepare_effect (initial a) base (h.position fit more) h.room h.grants.1 h.grants.2.1 h.grants.2.2).1

theorem Launch.begin_sum {keys : KeyTable} {old : Cache} (e : l.table.Encoding keys old (memory a)) :
    SumState l (stack a) (memory a) keys old G1.zero (memory (seeded a)) := by
  rw [h.installed fit more]
  exact h.literal.seed h.entry.inputs e h.entry.before_clear h.post

theorem Launch.seed_position :
    (seeded a).pc = base + 184#64 :=
  (prepare_effect (initial a) base (h.position fit more) h.room h.grants.1 h.grants.2.1 h.grants.2.2).2.2.1

theorem Launch.seed_stack : (seeded a).sp = (stack a).body :=
  (prepare_effect (initial a) base (h.position fit more) h.room h.grants.1 h.grants.2.1 h.grants.2.2).2.1.trans h.stack_eq

theorem Launch.seed_saved : Unchanged (memory (start a)) (memory (seeded a))
    (stackRegion (a.sp) 96) := by
  have e : regionSlice (stack a).localFrame 288 96 = stackRegion (a.sp) 96 := by
    change regionSlice (stackRegion (a.sp) 384) 288 96 = _
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have loc := h.entry.inputs.installs (oneAt base) (memory (initial a))
  have sv := loc.saved h.entry.inputs (start := 288) (size := 96)
    (by change 288 + 96 ≤ 384;decide) (by decide)
  rw [e,← h.installed fit more] at sv
  exact fun p hp => (sv p hp).trans (h.entry.choose_saved p hp)

theorem Launch.init_grants : InitGrants (runDecoded [firstKey] (initial a)) :=
  (prepare_effect (initial a) base (h.position fit more) h.room h.grants.1 h.grants.2.1 h.grants.2.2).2.2.2.2.2.2

theorem Launch.init_path :
    LinkedExecution (imageAt base) (initial a) (decodedEvents setup (initial a)) (seeded a) := by
  have live := (prepare_effect (initial a) base (h.position fit more) h.room h.grants.1 h.grants.2.1 h.grants.2.2).2.2.2.1
  exact ARM64.init_path base _ (h.entry.image _ h.effect) (h.position fit more) (live.trans h.live)

#print axioms Launch.grants
#print axioms Launch.installed
#print axioms Launch.begin_sum
#print axioms Launch.seed_position
#print axioms Launch.seed_stack
#print axioms Launch.seed_saved
#print axioms Launch.init_grants
#print axioms Launch.init_path

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
