import Proofs.BlsFastAggregateVerifyCached.X86Launch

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


open Crypto.BlsAggregateKeys (install)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice)
open EthLib.Cryptography.Bls (G1 Fp)

open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsXmd.X86_64 (record)

def seeded (a : Cpu) := prepared (initial a)

variable (h : Launch l msg dst base fast auth a)
include h

theorem Launch.grants :
    (∀ i : Fin 6, ReadWord auth (base+21576#64+BitVec.ofNat 64 (8 * i.val))) ∧
    (∀ i : Fin 18, WriteWord auth ((initial a).regs.get .rsp + BitVec.ofNat 64 (8 * i.val))) := by
  rw [h.stack_eq,← one_delta]
  exact ⟨h.read,h.write⟩

variable (fit : l.fits) (more : l.table.indices ≠ [])
include fit more

theorem Launch.installed :
    memory (seeded a) = install (memory (initial a)) (stack a).body (oneAt base) := by
  rw [← h.stack_eq,one_delta]
  exact (prepare_effect (initial a) base (h.position fit more) h.live h.room auth h.grants.2).1

theorem Launch.begin_sum {keys : KeyTable} {old : Cache} (e : l.table.Encoding keys old (memory a)) :
    SumState l (stack a) (memory a) keys old G1.zero (memory (seeded a)) := by
  rw [h.installed fit more]
  exact h.literal.seed h.entry.inputs e h.entry.before_clear h.post

theorem Launch.seed_position :
    (seeded a).rip = base + 277#64 :=
  (prepare_effect (initial a) base (h.position fit more) h.live h.room auth h.grants.2).2.2.1

theorem Launch.seed_stack : (seeded a).regs.get .rsp = (stack a).body :=
  (prepare_effect (initial a) base (h.position fit more) h.live h.room auth h.grants.2).2.1.trans h.stack_eq

theorem Launch.seed_saved : Unchanged (memory (start a)) (memory (seeded a))
    (stackRegion (a.regs.get .rsp) 48) := by
  have e : regionSlice (stack a).localFrame 328 48 = stackRegion (a.regs.get .rsp) 48 := by
    change regionSlice (stackRegion (a.regs.get .rsp) 376) 328 48 = _
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have loc := h.entry.inputs.installs (oneAt base) (memory (initial a))
  have sv := loc.saved h.entry.inputs (start := 328) (size := 48)
    (by change 328 + 48 ≤ 376;decide) (by decide)
  rw [e,← h.installed fit more] at sv
  have extra := h.extra.saved h.entry.inputs (start := 328) (size := 48)
    (by change 328 + 48 ≤ 376;decide) (by decide)
  rw [e] at extra
  exact fun p hp => (sv p hp).trans ((extra p hp).trans (h.entry.choose_saved h.valid p hp))

theorem Launch.advance :
    LinkedReplay (profileWrapperFamily fast base) auth (chosen (checked a))
      (record (chosen (checked a)).rip cursorCode (cursorRows (chosen (checked a)))) (initial a) := by
  have pos := h.entry.choice_pc h.valid h.table fit
  rw [if_neg more] at pos
  exact Wrapper.cursor_linked pos ((chosen_live _).trans h.entry.checked_live)
    (h.entry.image _ (h.entry.choose_effect h.valid)) h.entry.code h.cursor

theorem Launch.init_path :
    LinkedReplay (profileWrapperFamily fast base) auth (initial a)
      (parentTrace initCode (initial a)) (seeded a) :=
  X86_64.init_path _ base (h.position fit more) h.live h.room auth
    (h.entry.image _ h.effect) h.entry.code h.grants.1 h.grants.2

#print axioms Launch.grants
#print axioms Launch.installed
#print axioms Launch.begin_sum
#print axioms Launch.seed_position
#print axioms Launch.seed_stack
#print axioms Launch.seed_saved
#print axioms Launch.advance
#print axioms Launch.init_path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
