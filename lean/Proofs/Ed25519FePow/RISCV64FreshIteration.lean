import Proofs.Ed25519FePow.RISCV64FreshRound
import Reference.Ed25519FePow

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open EthLib.Base.ByteOrder (toLE)

def iterate (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => advanced (iterate s n)

def loopEvents (e : Nat) (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => loopEvents e s n ++
      roundEvents e ⟨254 - n, by omega⟩ (iterate s n)

structure Iteration {base : Addr} (c : Invocation base) (s : CPU) (n : Nat) : Prop where
  trace : BorrowedSailTrace (scope base c.cpu).protected s (loopEvents (exponentValue c.cpu) s n) (iterate s n)
  pc : (iterate s n).pc = base + (if n < 255 then 70#64 else 138#64)
  work : Working c (iterate s n)
  counter : n < 255 → (iterate s n).reg 9#5 = BitVec.ofNat 64 (254 - n)
  input : initialValue (iterate s n) = initialValue s
  value : accumulator (iterate s n) =
    foldedRounds (initialValue s) n (exponentPrefix (exponentValue c.cpu) n)
  kept : ∀ p, RoundPreserved s p → (iterate s n).mem.cells p = s.mem.cells p

set_option maxHeartbeats 1300000 in
theorem iterate_exact {base : Addr} {c : Invocation base} {s : CPU} (start : RoundStart c 254 s)
    (one : accumulator s = toLE 32 1) (n : Nat) (bound : n ≤ 255) :
    Iteration c s n := by
  induction n with
  | zero => exact ⟨.nil _, start.pc, start.working, fun _ => start.count, rfl, one, fun _ _ => rfl⟩
  | succ n ih =>
    let p := iterate s n
    let i : Fin 255 := ⟨254 - n, by omega⟩
    let e := exponentValue c.cpu
    have more : n < 255 := by omega
    have h := ih (by omega)
    have placement : RoundStart c i p :=
      ⟨by simpa only [more, if_true] using h.pc, h.counter more, h.work⟩
    obtain ⟨path, effect⟩ := execute_round placement
    refine ⟨h.trace.append path, ?_, effect.work, ?_, effect.input.trans h.input, ?_, ?_⟩
    · change (advanced p).pc = _
      rw [effect.pc]
      have branch : (0 < i.val) = (n + 1 < 255) := propext ⟨fun h => by
        change 0 < 254 - n at h; omega, fun h => by change 0 < 254 - n; omega⟩
      simp only [branch]
    · intro next
      change (advanced p).reg 9#5 = _
      rw [effect.count]
      change BitVec.ofNat 64 (254 - n) - BitVec.ofNat 64 1 = _
      have count : 254 - n = (254 - (n + 1)) + 1 := by omega
      rw [count, BitVec.ofNat_add, BitVec.add_sub_cancel]
    · change accumulator (advanced p) = _
      rw [effect.value, h.value, h.input, foldedRounds, ← exponentPrefix_parent e n more]
      change (if e.testBit (254 - n) then _ else _) =
        (if exponentPrefix e (n + 1) % 2 = 1 then _ else _)
      simp only [exponentPrefix_bit, decide_eq_true_eq]
      rfl
    · intro addr outside
      have stack : p.reg 2#5 = s.reg 2#5 := h.work.stack.trans start.working.stack.symm
      have keep : RoundPreserved p addr :=
        ⟨by rw [stack]; exact outside.scratch, by rw [stack]; exact outside.acc, by rw [stack]; exact outside.square⟩
      exact (effect.kept addr keep).trans (h.kept addr outside)

end Crypto.Ed25519.FePow.RISCV64
