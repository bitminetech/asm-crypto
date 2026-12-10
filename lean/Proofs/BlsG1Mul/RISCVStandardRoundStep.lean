import Proofs.BlsG1Mul.RISCVStandardRoundBody
import Proofs.BlsG1Mul.RISCVStandardLatch
import Proofs.BlsG1Mul.RISCVStandardPointerPreserved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure LoopPointers (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5
  result : t.reg 9#5 = s.reg 9#5
  scalar : t.reg 18#5 = s.reg 18#5
  point : t.reg 20#5 = s.reg 20#5
  literal : t.reg 21#5 = s.reg 21#5

theorem round_step (entry s : CPU) {p acc : G1 Fp} (i : Fin 256)
    (pc : s.pc = entry.pc + 78#64) (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (rights : WorkspaceRights s) (sp : (s.reg 2#5).toNat % 16 = 0)
    (code : CodeState entry s) (res : SelectionResources s) (literal : LiteralResources s)
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (current : pointValue s.mem (s.reg 2#5) = coordinates acc) :
    ∃ out events, Replay (imagesAt entry) s events out ∧
      out.pc = (if 0 < i.val then entry.pc + 78#64 else entry.pc + 194#64) ∧
      out.reg 19#5 = BitVec.ofNat 64 i.val - 1#64 ∧ LoopPointers s out ∧
      pointValue out.mem (out.reg 2#5) =
        coordinates (Crypto.BlsG1Mul.round (readLimbs s.mem (s.reg 18#5)).value i.val p acc) ∧
      pointValue out.mem (out.reg 20#5) = coordinates p ∧
      readLimbs out.mem (out.reg 18#5) = readLimbs s.mem (s.reg 18#5) ∧
      WorkspaceRights out ∧ CodeState entry out ∧ SelectionResources out ∧ LiteralResources out ∧
      (∀ addr, ¬(activeStack s).Contains addr → out.mem.cells addr = s.mem.cells addr) := by
  obtain ⟨a, evA, pathA, pcA, regsA, valueA, origA, scalarA, rightsA, codeA, resA, litA, frameA⟩ :=
    round_body entry s i pc index rights sp code res literal original current
  have idxA : a.reg 19#5 = BitVec.ofNat 64 i.val := regsA.index.trans index
  have effect := latch_effect a i idxA
  let out := execute latch a
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) a := by
    refine ⟨codeA.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (codeA.grants.executable .main) j (by omega)
  have pathB := latch_replay entry a codeA.loaded executable pcA
  have stack : out.reg 2#5 = a.reg 2#5 := effect.2.2.2 2#5 (by decide)
  have result : out.reg 9#5 = a.reg 9#5 := effect.2.2.2 9#5 (by decide)
  have scalar : out.reg 18#5 = a.reg 18#5 := effect.2.2.2 18#5 (by decide)
  have point : out.reg 20#5 = a.reg 20#5 := effect.2.2.2 20#5 (by decide)
  have lit : out.reg 21#5 = a.reg 21#5 := effect.2.2.2 21#5 (by decide)
  have mem : out.mem = a.mem := effect.2.2.1
  have frameB (addr) : out.mem.cells addr = a.mem.cells addr := by rw [mem]
  have rightsB := workspace_rights_preserved entry a out pathB rightsA stack
  have codeB := code_state_preserved entry a out pathB stack (fun addr _ => frameB addr) codeA
  have resB := selection_pointers_preserved entry a out pathB stack scalar point resA
  have litB := literal_pointers_preserved entry a out pathB stack lit (fun addr _ => frameB addr) litA
  have outPC : out.pc = (if 0 < i.val then entry.pc + 78#64 else entry.pc + 194#64) := by
    rw [effect.1, pcA]
    split <;> bv_omega
  refine ⟨out, evA ++ observations latch a, pathA.append pathB, outPC, ?_,
    ⟨stack.trans regsA.stack, result.trans regsA.result, scalar.trans regsA.scalar,
      point.trans regsA.point, lit.trans regsA.literal⟩, ?_, ?_, ?_,
    rightsB, codeB, resB, litB, ?_⟩
  · rw [effect.2.1, idxA]
  · rw [mem, stack]; exact valueA
  · rw [mem, point]; exact origA
  · rw [mem, scalar]; exact scalarA
  · intro addr away
    exact (frameB addr).trans (frameA addr away)

#print axioms round_step
end Crypto.BlsG1Mul.Standard.RISCV64
