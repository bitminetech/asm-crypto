import Proofs.BlsG1Mul.RISCVStandardImagePublic
import Proofs.BlsG1Mul.RISCVStandardInitFinalPair
import Proofs.BlsG1Mul.RISCVStandardLeavePublic
import Proofs.BlsG1Mul.Infinity

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem core_return_pair_bases (entry other a b : CPU)
    (sameEntryPC : entry.pc = other.pc) (sameEntrySP : entry.reg 2#5 = other.reg 2#5) {p q : G1 Fp}
    (pca : a.pc = entry.pc + 50#64) (pcb : b.pc = entry.pc + 50#64)
    (stackA : a.reg 2#5 = entry.reg 2#5 - 544#64) (stackB : b.reg 2#5 = other.reg 2#5 - 544#64)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (ra : SelectionResources a) (rb : SelectionResources b)
    (la : LiteralResources a) (lb : LiteralResources b)
    (da : FinalOutputResources (addAnchor entry a)) (db : FinalOutputResources (addAnchor entry b))
    (pa : pointValue a.mem (a.reg 20#5) = coordinates p) (pb : pointValue b.mem (b.reg 20#5) = coordinates q)
    (curveA : onCurve p) (curveB : onCurve q)
    (sameResult : a.reg 9#5 = b.reg 9#5) (sameScalar : a.reg 18#5 = b.reg 18#5)
    (samePoint : a.reg 20#5 = b.reg 20#5) (sameLiteral : a.reg 21#5 = b.reg 21#5)
    (valid : (savedArea entry).Valid) (validB : (savedArea other).Valid)
    (separateA : (activeStack a).Disjoint (savedArea entry)) (separateB : (activeStack b).Disjoint (savedArea other))
    (outputA : (pointRegion (a.reg 9#5)).Disjoint (savedArea entry)) (outputB : (pointRegion (b.reg 9#5)).Disjoint (savedArea other))
    (aligned : (entry.reg 1#5).toNat % 2 = 0) (alignedB : (other.reg 1#5).toNat % 2 = 0)
    (savedA : ∀ addr, (savedArea entry).Contains addr → a.mem.cells addr =
      (writeWords entry.mem (entry.reg 2#5-112#64) (fun i => entry.reg (frameSlot i).register) 13).cells addr)
    (savedB : ∀ addr, (savedArea other).Contains addr → b.mem.cells addr =
      (writeWords other.mem (other.reg 2#5-112#64) (fun i => other.reg (frameSlot i).register) 13).cells addr)
    (readsA : ∀ i < 13, (Access.read (a.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted a.mem = true)
    (readsB : ∀ i < 13, (Access.read (b.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted b.mem = true) :
    ∃ x y events, Replay (imagesAt entry) a events x ∧ Replay (imagesAt entry) b events y ∧
      ReturnFacts entry x ∧ ReturnFacts other y ∧ x.reg 10#5 = 0#64 ∧ y.reg 10#5 = 0#64 ∧
      pointValue x.mem (a.reg 9#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 18#5)).value p) ∧
      pointValue y.mem (b.reg 9#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 18#5)).value q) ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 18#5)).value p)
        (G1.mulNat p (readLimbs a.mem (a.reg 18#5)).value) = true ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 18#5)).value q)
        (G1.mulNat q (readLimbs b.mem (b.reg 18#5)).value) = true ∧
      (∀ addr, ¬(activeStack a).Contains addr → ¬(pointRegion (a.reg 9#5)).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → ¬(pointRegion (b.reg 9#5)).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = initFinalCount + leave.length := by
  have sameSP := stackA.trans ((congrArg (fun v => v - 544#64) sameEntrySP).trans stackB.symm)
  obtain ⟨ma,mb,ev,pathA,pathB,pcA,pcB,spA,spB,resA,resB,statusA,statusB,valA,valB,frameA,frameB,len⟩ :=
    init_final_pair entry a b pca pcb wa wb spa spb ca cb ra rb la lb da db pa pb rfl rfl sameSP sameResult sameScalar samePoint sameLiteral
  have saveMA (addr) (hit : (savedArea entry).Contains addr) := (frameA addr
    (fun h => separateA addr ⟨h,hit⟩) (fun h => outputA addr ⟨h,hit⟩)).trans (savedA addr hit)
  have saveMB (addr) (hit : (savedArea other).Contains addr) := (frameB addr
    (fun h => separateB addr ⟨h,hit⟩) (fun h => outputB addr ⟨h,hit⟩)).trans (savedB addr hit)
  have readMA (i) (hi : i < 13) :
      (Access.read (ma.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted ma.mem = true := by
    rw [spA]; exact pathA.keeps_access _ (readsA i hi)
  have readMB (i) (hi : i < 13) :
      (Access.read (mb.reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted mb.mem = true := by
    rw [spB]; exact pathB.keeps_access _ (readsB i hi)
  have execA : Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) a := by
    refine ⟨ca.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (ca.grants.executable .main) i (by omega)
  have execB : Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) b := by
    refine ⟨cb.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (cb.grants.executable .main) i (by omega)
  have leaveA := leave_phase entry ma (pathA.keeps_code ca.loaded) (pathA.keeps_exec execA)
    pcA valid (spA.trans stackA) aligned saveMA readMA
  have imageEq := images_public entry other sameEntryPC
  have loadedB : Crypto.RISCV64.Linked.Loaded (imagesAt other) mb.mem := by rw [← imageEq]; exact pathB.keeps_code cb.loaded
  have executableB : Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt other).bytes .main) ((imagesAt other).address .main) mb := by
    rw [← imageEq]
    exact pathB.keeps_exec execB
  have pcBOther : mb.pc = other.pc + 204#64 := by rw [← sameEntryPC]; exact pcB
  have leaveB' := leave_phase other mb loadedB executableB pcBOther validB (spB.trans stackB) alignedB saveMB readMB
  have leaveB : Replay (imagesAt entry) mb (observations leave mb) (execute leave mb) ∧
      ReturnFacts other (execute leave mb) ∧ (execute leave mb).reg 10#5 = 0#64 ∧ (execute leave mb).mem = mb.mem := by
    rw [imageEq]
    exact leaveB' 
  have traceEq := leave_public (pcA.trans pcB.symm) (spA.trans (sameSP.trans spB.symm))
  refine ⟨execute leave ma,execute leave mb,ev ++ observations leave ma,pathA.append leaveA.1,?_,
    leaveA.2.1,leaveB.2.1,leaveA.2.2.1,leaveB.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [traceEq]; exact pathB.append leaveB.1
  · rw [leaveA.2.2.2]; exact valA
  · rw [leaveB.2.2.2]; exact valB
  · exact Crypto.BlsG1Mul.reference_projective_all _ p (readLimbs a.mem (a.reg 18#5)).value_lt curveA
  · exact Crypto.BlsG1Mul.reference_projective_all _ q (readLimbs b.mem (b.reg 18#5)).value_lt curveB
  · intro addr away outAway; rw [leaveA.2.2.2]; exact frameA addr away outAway
  · intro addr away outAway; rw [leaveB.2.2.2]; exact frameB addr away outAway

  · simp only [List.length_append, observations_count, len]

#print axioms core_return_pair_bases
end Crypto.BlsG1Mul.Standard.RISCV64
