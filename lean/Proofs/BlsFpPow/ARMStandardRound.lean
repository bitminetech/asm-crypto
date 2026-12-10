import Proofs.BlsFpPow.ARMStandardRoundBody
import Proofs.BlsFpPow.ARMRoundEntry

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (latch_registers index_decreases)
open Crypto.Kzg.FrInverse.ARM64 (decrement counter_latch)
open EthLib.Cryptography.Bls (Fp)

def roundLatch : List Instr := [decrement, .bCond .GE (-152#64)]

structure RoundEntry {base : Word} (c : Invocation base) (s : State) (a : Fp) (left n : Nat) : Prop where
  work : WorkingMemory c s
  live : s.status = .Running
  pc : s.pc = base + (if left = 0 then 436#64 else 280#64)
  index : left ≠ 0 → s.readReg64 .x21 = BitVec.ofNat 64 (left - 1)
  destination : s.readReg64 .x19 = (outputArea c.cpu).base
  address : s.readReg64 .x20 = (exponentArea c.cpu).base
  acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n
  table : ∀ j : Fin 16, 0 < j.val →
    (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem execute_round {base : Word} (c : Invocation base) {s : State} {a : Fp} {left n : Nat}
    (entry : RoundEntry c s a left n) (positive : 0 < left) (fits : left ≤ 96)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      RoundEntry c out a (left - 1) (n * 16 + digit c.exponentWords.value (left - 1)) := by
  let i : Fin 96 := ⟨left - 1, by omega⟩
  have atBody : s.pc = base + 280#64 := by simpa only [Nat.ne_of_gt positive, if_false] using entry.pc
  obtain ⟨mid, early, body, value, other, midPC, stack, active, working, wcode, pcode, r19, r20, r21⟩ :=
    round_body c i entry.work entry.live atBody (entry.index (Nat.ne_of_gt positive)) entry.address
      wrapper product a n entry.acc entry.table
  have index : mid.readReg64 .x21 = BitVec.ofNat 64 i.val := r21.trans (entry.index (Nat.ne_of_gt positive))
  let out := runDecoded roundLatch mid
  have effect := counter_latch mid ⟨i.val, by have := i.isLt; omega⟩ 152#64 index
  have activeOut : out.status = .Running := effect.2.2.2.trans active
  have bytes : Checked 428 roundLatch := by decide +kernel
  obtain ⟨late, _, latch⟩ := wrapper_fragment bytes midPC wcode activeOut
  have memory : out.mem = mid.mem := effect.2.2.1
  have sp : out.sp = mid.sp := latch_registers mid .GE (-152#64) .sp (by decide)
  have exp : out.readReg64 .x20 = mid.readReg64 .x20 := latch_registers mid .GE (-152#64) .x20 (by decide)
  refine ⟨out, early ++ late, body.append latch, ⟨?_, activeOut, ?_, ?_, (latch_registers mid .GE (-152#64) .x19 (by decide)).trans (r19.trans entry.destination), exp.trans (r20.trans entry.address), ?_, ?_⟩⟩
  · refine ⟨sp.trans working.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside; rw [memory]; exact working.sameOutsideStack p outside
    · intro p len read; rw [memory]; exact working.readable p len read
    · intro p len; rw [memory]; exact working.writable p len
    · intro p saved; rw [memory]; exact working.saved p saved
  · have branch := effect.1
    change out.pc = _ at branch
    rw [branch, midPC]
    by_cases done : left - 1 = 0
    · simp [i, done, BitVec.add_assoc]
    · have p : 0 < left - 1 := Nat.pos_of_ne_zero done
      simp only [i, done, p, if_true, if_false]
      bv_omega
  · intro more
    change out.readReg64 .x21 = _
    have decreased : out.readReg64 .x21 = mid.readReg64 .x21 - 1#64 := effect.2.1
    rw [decreased, index]
    exact index_decreases i.val (Nat.pos_of_ne_zero more)
  · rw [memory]; exact value
  · intro j pos
    rw [memory, other (tableSlot j) (by change 2 ≤ j.val + 1; omega)]
    exact entry.table j pos

end Crypto.BlsFpPow.ARM64.Standard
