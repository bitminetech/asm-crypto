import Proofs.BlsG1Mul.RISCVStandardOuterCounts
import Proofs.BlsG1Mul.RISCVStandardAddReady
import Proofs.BlsG1Mul.RISCVStandardAddPair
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

theorem add_head_public {a b : CPU} (pc : a.pc = b.pc) : addHead a = addHead b := by
  unfold addHead
  rw [add_setup_public pc]
  congr 1
  apply linked_call_public
  rw [(add_effect a).2.2.2.2.2, (add_effect b).2.2.2.2.2, pc]

theorem add_phase_pair (entry a b : CPU) {p q r u : G1 Fp}
    (pca : a.pc = entry.pc + 178#64) (pcb : b.pc = entry.pc + 178#64)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (pa : pointValue a.mem (a.reg 2#5 + 288#64) = coordinates p)
    (qa : pointValue a.mem (a.reg 2#5 + 144#64) = coordinates q)
    (pb : pointValue b.mem (b.reg 2#5 + 288#64) = coordinates r)
    (qb : pointValue b.mem (b.reg 2#5 + 144#64) = coordinates u)
    (sameSP : a.reg 2#5 = b.reg 2#5) :
    ∃ x y events, Replay (imagesAt entry) a events x ∧ Replay (imagesAt entry) b events y ∧
      x.pc = entry.pc + 188#64 ∧ y.pc = entry.pc + 188#64 ∧
      LoopRegisters a x ∧ LoopRegisters b y ∧
      pointValue x.mem (a.reg 2#5) = coordinates (p.add q) ∧
      pointValue y.mem (b.reg 2#5) = coordinates (r.add u) ∧
      (∀ addr, ¬(activeStack a).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = addCount := by
  have ra := add_ready entry a pca wa spa ca pa qa
  have rb := add_ready entry b pcb wb spb cb pb qb
  have same : Crypto.BlsG1Add.Standard.RISCV64.SamePublic (addEntry a) (addEntry b) := by
    refine ⟨ra.pc.trans rb.pc.symm, ra.sp.trans (sameSP.trans rb.sp.symm), ?_, ?_, ?_, ra.ra.trans rb.ra.symm⟩
    · rw [ra.first, rb.first, ra.sp, rb.sp, sameSP]
    · rw [ra.second, rb.second, ra.sp, rb.sp, sameSP]
    · rw [ra.output, rb.output, ra.sp, rb.sp, sameSP]
  obtain ⟨x,y,tail,xa,xb,va,vb,reta,retb,fa,fb,tailCount⟩ :=
    add_group_pair entry (addEntry a) (addEntry b) ra.work rb.work ra.aligned rb.aligned
      ra.returnAligned rb.returnAligned ra.first rb.first ra.second rb.second ra.output rb.output ra.code rb.code
      ra.pc rb.pc ra.left ra.right rb.left rb.right same
  have heada := add_entry_saved a
  have headb := add_entry_saved b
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
  have frameA := add_frame_workspace (addEntry a) x ra.work.valid ra.output fa
  have frameB := add_frame_workspace (addEntry b) y rb.work.valid rb.output fb
  have headEq : addHead a = addHead b := add_head_public (pca.trans pcb.symm)
  refine ⟨x,y,addHead a ++ tail,ra.path.append xa,?_,reta.pc.trans ra.ra,retb.pc.trans rb.ra,regsA,regsB,?_,?_,?_,?_,?_⟩
  · rw [headEq]; exact rb.path.append xb
  · simpa only [ra.sp] using va
  · simpa only [rb.sp] using vb
  · intro addr away
    have region : activeStack (addEntry a) = activeStack a := by unfold activeStack; rw [ra.sp]
    exact (frameA addr (by rwa [region])).trans (by rw [ra.memory])
  · intro addr away
    have region : activeStack (addEntry b) = activeStack b := by unfold activeStack; rw [rb.sp]
    exact (frameB addr (by rwa [region])).trans (by rw [rb.memory])
  · simp only [addCount, addHead, List.length_append, observations_count, List.length_cons, List.length_nil, Nat.zero_add, tailCount]

#print axioms add_phase_pair
end Crypto.BlsG1Mul.Standard.RISCV64
