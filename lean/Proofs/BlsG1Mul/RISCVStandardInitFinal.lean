import Proofs.BlsG1Mul.RISCVStandardInitPhase
import Proofs.BlsG1Mul.RISCVStandardLoopFinal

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

theorem init_final (entry s : CPU) {p : G1 Fp} {k : Nat}
    (pc : s.pc = entry.pc + 50#64)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (dst : FinalOutputResources (addAnchor entry s))
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (scalar : (readLimbs s.mem (s.reg 18#5)).value = k) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = entry.pc + 204#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.reg 10#5 = 0#64 ∧
      pointValue out.mem (s.reg 9#5) = coordinates (Crypto.BlsG1Mul.reference k p) ∧
      (∀ addr, ¬(activeStack s).Contains addr → ¬(pointRegion (s.reg 9#5)).Contains addr →
        out.mem.cells addr = s.mem.cells addr) := by
  obtain ⟨mid, ev, path, pcMid, idx, stack, result, scReg, ptReg, litReg, zero,
    work, codeMid, resMid, litMid, dstMid, frame⟩ :=
    init_phase entry s pc rights sp code res literal dst
  have aligned : (mid.reg 2#5).toNat % 16 = 0 := by rw [stack]; exact sp
  have pt : pointValue mid.mem (s.reg 20#5) = pointValue s.mem (s.reg 20#5) := by
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ res.pointRead.valid
    intro a hit
    exact frame a (fun overlap => res.pointAway a ⟨overlap, hit⟩)
  have sc := Crypto.P256.PointLoad.read_limbs_on res.scalarRead.valid
    (fun a hit => frame a (fun overlap => res.scalarAway a ⟨overlap, hit⟩)) 0
    (by change 0 + 32 ≤ 32; decide)
  have originalMid : pointValue mid.mem (mid.reg 20#5) = coordinates p := by rw [ptReg, pt]; exact original
  have scalarMid : (readLimbs mid.mem (mid.reg 18#5)).value = k := by
    rw [scReg]
    have same : readLimbs mid.mem (s.reg 18#5) = readLimbs s.mem (s.reg 18#5) := by simpa [scalarRegion] using sc
    rw [same]; exact scalar
  obtain ⟨out, tail, pathTail, outPC, outSP, outResult, status, value, frameTail⟩ :=
    loop_final entry mid pcMid idx work aligned codeMid resMid litMid dstMid originalMid zero scalarMid
  have outside (addr) (away : ¬(activeStack s).Contains addr)
      (outAway : ¬(pointRegion (s.reg 9#5)).Contains addr) :
      out.mem.cells addr = s.mem.cells addr := by
    have same : activeStack mid = activeStack s := by unfold activeStack; rw [stack]
    have o : ¬(pointRegion (mid.reg 9#5)).Contains addr := by rw [result]; exact outAway
    exact (frameTail addr (by rwa [same]) o).trans (frame addr away)
  refine ⟨out, ev ++ tail, path.append pathTail, outPC, outSP.trans stack,
    outResult.trans result, status, ?_, outside⟩
  rwa [result] at value

#print axioms init_final
end Crypto.BlsG1Mul.Standard.RISCV64
