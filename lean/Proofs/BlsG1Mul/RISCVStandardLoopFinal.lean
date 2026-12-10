import Proofs.BlsG1Mul.RISCVStandardLoop
import Proofs.BlsG1Mul.RISCVStandardFinalReady

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem loop_final (entry s : CPU) {p : G1 Fp} {k : Nat}
    (pc : s.pc = entry.pc + 78#64) (index : s.reg 19#5 = BitVec.ofNat 64 255)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (dst : FinalOutputResources (addAnchor entry s))
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (current : pointValue s.mem (s.reg 2#5) = coordinates (G1.zero : G1 Fp))
    (scalar : (readLimbs s.mem (s.reg 18#5)).value = k) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 204#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 10#5 = 0#64 ∧
      pointValue out.mem (s.reg 9#5) = coordinates (Crypto.BlsG1Mul.reference k p) ∧
      (∀ addr, ¬(activeStack s).Contains addr → ¬(pointRegion (s.reg 9#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  obtain ⟨mid, ev, path, pcMid, regs, val, orig, scal, work, codeMid, resMid, litMid, frame⟩ :=
    loop_run 255 (by decide) entry s pc index rights sp code res literal original current scalar
  have aligned : (mid.reg 2#5).toNat % 16 = 0 := by rw [regs.stack]; exact sp
  have dstMid := output_anchor_preserved entry s mid path regs.stack regs.result regs.literal dst
  obtain ⟨out, tail, pathTail, outPC, outSP, outResult, status, value, frameTail⟩ :=
    final_ready entry mid pcMid work aligned codeMid litMid dstMid val
  have outside (addr) (away : ¬(activeStack s).Contains addr)
      (outAway : ¬(pointRegion (s.reg 9#5)).Contains addr) :
      out.mem.cells addr = s.mem.cells addr := by
    have same : activeStack mid = activeStack s := by unfold activeStack; rw [regs.stack]
    have o : ¬(pointRegion (mid.reg 9#5)).Contains addr := by rw [regs.result]; exact outAway
    exact (frameTail addr (by rwa [same]) o).trans (frame addr away)
  refine ⟨out, ev ++ tail, path.append pathTail, outPC, outSP.trans regs.stack,
    outResult.trans regs.result, status, ?_, outside⟩
  rw [regs.result] at value
  simpa only [Crypto.BlsG1Mul.reference] using value

#print axioms loop_final
end Crypto.BlsG1Mul.Standard.RISCV64
