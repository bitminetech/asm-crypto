import Proofs.BlsG1Mul.RISCVStandardOuterCounts
import Proofs.BlsG1Mul.RISCVStandardDoubleReady
import Proofs.BlsG1Mul.RISCVStandardDoublePair
import Proofs.BlsG1Mul.RISCVStandardCallPublic

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (coordinates pointValue)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_head_public {a b : CPU} (pc : a.pc = b.pc) : doubleHead a = doubleHead b := by
  unfold doubleHead
  rw [double_setup_public pc]
  congr 1
  apply linked_call_public
  rw [(double_effect a).2.2.2.2, (double_effect b).2.2.2.2, pc]

theorem double_phase_pair (entry a b : CPU) {p q : G1 Fp}
    (pca : a.pc = entry.pc + 78#64) (pcb : b.pc = entry.pc + 78#64)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (pa : pointValue a.mem (a.reg 2#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 2#5) = coordinates q)
    (sameSP : a.reg 2#5 = b.reg 2#5) :
    ∃ x y events, Replay (imagesAt entry) a events x ∧ Replay (imagesAt entry) b events y ∧
      x.pc = entry.pc + 86#64 ∧ y.pc = entry.pc + 86#64 ∧
      LoopRegisters a x ∧ LoopRegisters b y ∧
      pointValue x.mem (a.reg 2#5 + 288#64) = coordinates p.double ∧
      pointValue y.mem (b.reg 2#5 + 288#64) = coordinates q.double ∧
      (∀ addr, ¬(activeStack a).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = doubleCount := by
  have ra := double_ready entry a pca wa spa ca pa
  have rb := double_ready entry b pcb wb spb cb pb
  have same : Crypto.BlsG1Double.Standard.RISCV64.SamePublic (doubleEntry a) (doubleEntry b) := by
    refine ⟨ra.pc.trans rb.pc.symm, ra.sp.trans (sameSP.trans rb.sp.symm), ?_, ?_, ra.ra.trans rb.ra.symm⟩
    · exact ra.input.trans ((ra.sp.trans (sameSP.trans rb.sp.symm)).trans rb.input.symm)
    · rw [ra.output, rb.output, ra.sp, rb.sp, sameSP]
  obtain ⟨x,y,tail,xa,xb,va,vb,reta,retb,fa,fb,tailCount⟩ :=
    double_group_pair entry (doubleEntry a) (doubleEntry b) ra.work rb.work ra.aligned rb.aligned
      ra.returnAligned rb.returnAligned ra.input rb.input ra.output rb.output ra.code rb.code
      ra.pc rb.pc ra.value rb.value same
  have heada := double_entry_saved a
  have headb := double_entry_saved b
  have regsA : LoopRegisters a x := by
    refine ⟨reta.sp.trans ra.sp, ?_, ?_, ?_, ?_, ?_⟩
    · exact (reta.saved ⟨2, by decide⟩).trans heada.1
    · exact (reta.saved ⟨3, by decide⟩).trans heada.2.1
    · exact (reta.saved ⟨4, by decide⟩).trans heada.2.2.1
    · exact (reta.saved ⟨5, by decide⟩).trans heada.2.2.2.1
    · exact (reta.saved ⟨6, by decide⟩).trans heada.2.2.2.2
  have regsB : LoopRegisters b y := by
    refine ⟨retb.sp.trans rb.sp, ?_, ?_, ?_, ?_, ?_⟩
    · exact (retb.saved ⟨2, by decide⟩).trans headb.1
    · exact (retb.saved ⟨3, by decide⟩).trans headb.2.1
    · exact (retb.saved ⟨4, by decide⟩).trans headb.2.2.1
    · exact (retb.saved ⟨5, by decide⟩).trans headb.2.2.2.1
    · exact (retb.saved ⟨6, by decide⟩).trans headb.2.2.2.2
  have frameA := double_frame_workspace (doubleEntry a) x ra.work.valid ra.output fa
  have frameB := double_frame_workspace (doubleEntry b) y rb.work.valid rb.output fb
  have headEq : doubleHead a = doubleHead b := double_head_public (pca.trans pcb.symm)
  refine ⟨x,y,doubleHead a ++ tail,ra.path.append xa,?_,reta.pc.trans ra.ra,retb.pc.trans rb.ra,regsA,regsB,?_,?_,?_,?_,?_⟩
  · rw [headEq]; exact rb.path.append xb
  · simpa only [ra.sp] using va
  · simpa only [rb.sp] using vb
  · intro addr away
    have region : activeStack (doubleEntry a) = activeStack a := by unfold activeStack; rw [ra.sp]
    exact (frameA addr (by rwa [region])).trans (by rw [ra.memory])
  · intro addr away
    have region : activeStack (doubleEntry b) = activeStack b := by unfold activeStack; rw [rb.sp]
    exact (frameB addr (by rwa [region])).trans (by rw [rb.memory])
  · simp only [doubleCount, doubleHead, List.length_append, observations_count, List.length_cons, List.length_nil, Nat.zero_add, tailCount]

#print axioms double_phase_pair
end Crypto.BlsG1Mul.Standard.RISCV64
