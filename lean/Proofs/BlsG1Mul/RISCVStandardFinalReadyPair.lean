import Proofs.BlsG1Mul.RISCVStandardFinalPhasePair
import Proofs.BlsG1Mul.RISCVStandardFinalReady

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem final_ready_pair (entry a b : CPU) {p q : G1 Fp}
    (pca : a.pc = entry.pc + 194#64) (pcb : b.pc = entry.pc + 194#64)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (la : LiteralResources a) (lb : LiteralResources b)
    (da : FinalOutputResources (addAnchor entry a)) (db : FinalOutputResources (addAnchor entry b))
    (pa : pointValue a.mem (a.reg 2#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 2#5) = coordinates q)
    (sameSP : a.reg 2#5 = b.reg 2#5) (sameResult : a.reg 9#5 = b.reg 9#5)
    (sameLiteral : a.reg 21#5 = b.reg 21#5) :
    ∃ x y events, Replay (imagesAt entry) a events x ∧ Replay (imagesAt entry) b events y ∧
      x.pc = entry.pc + 204#64 ∧ y.pc = entry.pc + 204#64 ∧
      x.reg 2#5 = a.reg 2#5 ∧ y.reg 2#5 = b.reg 2#5 ∧
      x.reg 9#5 = a.reg 9#5 ∧ y.reg 9#5 = b.reg 9#5 ∧
      x.reg 10#5 = 0#64 ∧ y.reg 10#5 = 0#64 ∧
      pointValue x.mem (a.reg 9#5) = coordinates (p.add G1.zero) ∧
      pointValue y.mem (b.reg 9#5) = coordinates (q.add G1.zero) ∧
      (∀ addr, ¬(activeStack a).Contains addr → ¬(pointRegion (a.reg 9#5)).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → ¬(pointRegion (b.reg 9#5)).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = finalCount := by
  have ra := final_call_ready entry a pca wa spa ca pa
  have rb := final_call_ready entry b pcb wb spb cb pb
  have savedA := final_entry_saved a
  have savedB := final_entry_saved b
  have litA := literal_pointers_preserved entry a (finalEntry a) ra.path ra.sp savedA.2.2.2.2
    (fun addr _ => by rw [ra.memory]) la
  have litB := literal_pointers_preserved entry b (finalEntry b) rb.path rb.sp savedB.2.2.2.2
    (fun addr _ => by rw [rb.memory]) lb
  have dstA := output_anchor_preserved entry a (finalEntry a) ra.path ra.sp savedA.1 savedA.2.2.2.2 da
  have dstB := output_anchor_preserved entry b (finalEntry b) rb.path rb.sp savedB.1 savedB.2.2.2.2 db
  rw [add_anchor_at_call entry (finalEntry a) ra.pc] at dstA
  rw [add_anchor_at_call entry (finalEntry b) rb.pc] at dstB
  exact final_phase_pair entry a b pca pcb wa wb spa spb ca cb litA litB dstA dstB pa pb sameSP sameResult sameLiteral

#print axioms final_ready_pair
end Crypto.BlsG1Mul.Standard.RISCV64
