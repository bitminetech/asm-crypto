import Proofs.BlsG1Mul.RISCVStandardOuterCounts
import Proofs.BlsG1Mul.RISCVStandardFinalCallReady
import Proofs.BlsG1Mul.RISCVStandardFinalPair
import Proofs.BlsG1Mul.RISCVStandardCallPublic

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem final_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations finalArgs s = observations finalArgs t := by
  simp (config := {decide := true}) [final_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, pc]

theorem final_head_public {a b : CPU} (pc : a.pc = b.pc) : finalHead a = finalHead b := by
  unfold finalHead
  rw [final_setup_public pc]
  congr 1
  apply linked_call_public
  rw [(final_effect a).2.2.2.2.2, (final_effect b).2.2.2.2.2, pc]

theorem final_phase_pair (entry a b : CPU) {p q : G1 Fp}
    (pca : a.pc = entry.pc + 194#64) (pcb : b.pc = entry.pc + 194#64)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (la : LiteralResources (finalEntry a)) (lb : LiteralResources (finalEntry b))
    (da : FinalOutputResources (finalEntry a)) (db : FinalOutputResources (finalEntry b))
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
  have same : Crypto.BlsG1Add.Standard.RISCV64.SamePublic (finalEntry a) (finalEntry b) := by
    refine ⟨ra.pc.trans rb.pc.symm, ra.sp.trans (sameSP.trans rb.sp.symm), ?_, ?_, ?_, ra.ra.trans rb.ra.symm⟩
    · rw [ra.first, rb.first, ra.sp, rb.sp, sameSP]
    · rw [ra.second, rb.second, savedA.2.2.2.2, savedB.2.2.2.2, sameLiteral]
    · rw [ra.output, rb.output, savedA.1, savedB.1, sameResult]
  have zeroA : pointValue (finalEntry a).mem ((finalEntry a).reg 21#5) = coordinates (G1.zero : G1 Fp) :=
    infinity_point_of_model _ _ la.loaded
  have zeroB : pointValue (finalEntry b).mem ((finalEntry b).reg 21#5) = coordinates (G1.zero : G1 Fp) :=
    infinity_point_of_model _ _ lb.loaded
  obtain ⟨x,y,tail,pathA,pathB,valA,valB,retA,retB,statusA,statusB,frameA,frameB,tailCount⟩ :=
    final_group_pair entry (finalEntry a) (finalEntry b) ra.work rb.work ra.aligned rb.aligned ra.returnAligned rb.returnAligned
      ra.first rb.first ra.second rb.second ra.output rb.output ra.code rb.code la lb da db ra.pc rb.pc ra.left zeroA rb.left zeroB same
  have headEq := final_head_public (pca.trans pcb.symm)
  refine ⟨x,y,finalHead a ++ tail,ra.path.append pathA,?_,retA.pc.trans ra.ra,retB.pc.trans rb.ra,
    retA.sp.trans ra.sp,retB.sp.trans rb.sp,(retA.saved ⟨2, by decide⟩).trans savedA.1,
    (retB.saved ⟨2, by decide⟩).trans savedB.1,statusA,statusB,?_,?_,?_,?_,?_⟩
  · rw [headEq]; exact rb.path.append pathB
  · simpa only [savedA.1] using valA
  · simpa only [savedB.1] using valB
  · intro addr away outAway
    apply (frameA addr ?_).trans (by rw [ra.memory])
    intro hit
    change (pointRegion ((finalEntry a).reg 12#5)).Contains addr ∨
      (Crypto.BlsG1Add.Standard.RISCV64.stackRegion (finalEntry a)).Contains addr at hit
    rcases hit with h | h
    · apply outAway; rwa [ra.output, savedA.1] at h
    · apply away
      have stackHit := add_stack_inside (finalEntry a) ra.work.valid addr h
      have region : activeStack (finalEntry a) = activeStack a := by unfold activeStack; rw [ra.sp]
      rwa [region] at stackHit
  · intro addr away outAway
    apply (frameB addr ?_).trans (by rw [rb.memory])
    intro hit
    change (pointRegion ((finalEntry b).reg 12#5)).Contains addr ∨
      (Crypto.BlsG1Add.Standard.RISCV64.stackRegion (finalEntry b)).Contains addr at hit
    rcases hit with h | h
    · apply outAway; rwa [rb.output, savedB.1] at h
    · apply away
      have stackHit := add_stack_inside (finalEntry b) rb.work.valid addr h
      have region : activeStack (finalEntry b) = activeStack b := by unfold activeStack; rw [rb.sp]
      rwa [region] at stackHit
  · simp only [finalCount, finalHead, List.length_append, observations_count, List.length_cons, List.length_nil, Nat.zero_add, tailCount]

#print axioms final_phase_pair
end Crypto.BlsG1Mul.Standard.RISCV64
