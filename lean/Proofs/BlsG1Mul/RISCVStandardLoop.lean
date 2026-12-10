import Proofs.BlsG1Mul.RISCVStandardRoundStep

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem loop_run (n : Nat) (bound : n < 256) (entry s : CPU) {p acc : G1 Fp} {k : Nat}
    (pc : s.pc = entry.pc + 78#64) (index : s.reg 19#5 = BitVec.ofNat 64 n)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (current : pointValue s.mem (s.reg 2#5) = coordinates acc)
    (scalar : (readLimbs s.mem (s.reg 18#5)).value = k) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 194#64 ∧ LoopPointers s out ∧
      pointValue out.mem (out.reg 2#5) = coordinates (Crypto.BlsG1Mul.run k p (n+1) acc) ∧
      pointValue out.mem (out.reg 20#5) = coordinates p ∧
      (readLimbs out.mem (out.reg 18#5)).value = k ∧
      WorkspaceRights out ∧ CodeState entry out ∧ SelectionResources out ∧ LiteralResources out ∧
      (∀ addr, ¬(activeStack s).Contains addr → out.mem.cells addr = s.mem.cells addr) := by
  induction n generalizing s acc with
  | zero =>
    let i : Fin 256 := ⟨0, by decide⟩
    obtain ⟨out, events, path, next, counter, pointers, value, orig, scal, work, codeOut, resOut, litOut, frame⟩ :=
      round_step entry s i pc index rights sp code res literal original current
    refine ⟨out, events, path, ?_, pointers, ?_, orig, ?_, work, codeOut, resOut, litOut, frame⟩
    · simpa [i] using next
    · simpa [Crypto.BlsG1Mul.run, i, scalar] using value
    · rw [scal]; exact scalar
  | succ n ih =>
    let i : Fin 256 := ⟨n+1, bound⟩
    obtain ⟨mid, ev, path, next, counter, pointers, value, orig, scal, work, codeMid, resMid, litMid, frame⟩ :=
      round_step entry s i pc index rights sp code res literal original current
    have nextPC : mid.pc = entry.pc + 78#64 := by simpa [i] using next
    have count : mid.reg 19#5 = BitVec.ofNat 64 n := by
      rw [counter]
      dsimp [i]
      have : n < 256 := by omega
      bv_omega
    have aligned : (mid.reg 2#5).toNat % 16 = 0 := by rw [pointers.stack]; exact sp
    have scalarMid : (readLimbs mid.mem (mid.reg 18#5)).value = k := by rw [scal]; exact scalar
    have valueMid : pointValue mid.mem (mid.reg 2#5) =
        coordinates (Crypto.BlsG1Mul.round k (n+1) p acc) := by
      simpa [i, scalar] using value
    obtain ⟨out, tail, pathTail, pcTail, regsTail, valTail, origTail, scalarTail,
      workTail, codeTail, resTail, litTail, frameTail⟩ :=
      ih (by omega) mid nextPC count work aligned codeMid resMid litMid orig valueMid scalarMid
    have region : activeStack mid = activeStack s := by unfold activeStack; rw [pointers.stack]
    have outside (addr) (away : ¬(activeStack s).Contains addr) : out.mem.cells addr = s.mem.cells addr :=
      (frameTail addr (by rwa [region])).trans (frame addr away)
    have regs : LoopPointers s out :=
      ⟨regsTail.stack.trans pointers.stack, regsTail.result.trans pointers.result,
       regsTail.scalar.trans pointers.scalar, regsTail.point.trans pointers.point,
       regsTail.literal.trans pointers.literal⟩
    refine ⟨out, ev ++ tail, path.append pathTail, pcTail, regs, ?_, origTail, scalarTail,
      workTail, codeTail, resTail, litTail, outside⟩
    simpa [Crypto.BlsG1Mul.run] using valTail

#print axioms loop_run
end Crypto.BlsG1Mul.Standard.RISCV64
