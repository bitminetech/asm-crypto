import Proofs.BlsFpPow.ARMStandardFirstLatch
import Proofs.BlsFpPow.ARMStandardRounds

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse.ARM64 (decrement)
open Crypto.BlsFpPow.ARM64 (latch_registers index_decreases)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem first_latched_exact {base : Word} (c : Invocation base) {s : State} (a : Fp) (n : Nat) (i : Fin 96)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 272#64)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (destination : s.readReg64 .x19 = (outputArea c.cpu).base)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (table : ∀ j : Fin 16, 0 < j.val →
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded firstLatch s) ∧ RoundEntry c (runDecoded firstLatch s) a i.val n := by
  let out := runDecoded firstLatch s
  have effect := first_progress s i index
  have running : out.status = .Running := effect.2.2.2.trans live
  have bytes : Checked 272 firstLatch := by decide +kernel
  obtain ⟨events, _, path⟩ := wrapper_fragment bytes pc wrapper running
  have memory : out.mem = s.mem := effect.2.2.1
  have stack : out.sp = s.sp := latch_registers s .LT 160#64 .sp (by decide)
  have exp : out.readReg64 .x20 = s.readReg64 .x20 := latch_registers s .LT 160#64 .x20 (by decide)
  refine ⟨events, path, ⟨?_, running, ?_, ?_, (latch_registers s .LT 160#64 .x19 (by decide)).trans destination, exp.trans address, ?_, ?_⟩⟩
  · refine ⟨stack.trans work.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside; rw [memory]; exact work.sameOutsideStack p outside
    · intro p len read; rw [memory]; exact work.readable p len read
    · intro p len; rw [memory]; exact work.writable p len
    · intro p saved; rw [memory]; exact work.saved p saved
  · change out.pc = _
    rw [effect.1, pc]
    by_cases zero : i.val = 0 <;> simp only [zero, if_true, if_false, BitVec.add_assoc] <;> rfl
  · intro nz
    have decreased : out.readReg64 .x21 = s.readReg64 .x21 - 1#64 := effect.2.1
    rw [decreased, index]
    exact index_decreases i.val (Nat.pos_of_ne_zero nz)
  · rw [memory]; exact acc
  · intro j pos; rw [memory]; exact table j pos


end Crypto.BlsFpPow.ARM64.Standard
