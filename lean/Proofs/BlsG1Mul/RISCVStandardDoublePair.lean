import Proofs.BlsG1Mul.RISCVStandardChildPublicBases
import Proofs.BlsG1Mul.RISCVStandardGroupChildren

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsFp6Mul.RISCV64 (view view_pc view_register)
open EthLib.Cryptography.Bls (Fp G1)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_group_pair (entry a b : CPU) {p q : G1 Fp}
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (raa : (a.reg 1#5).toNat % 2 = 0) (rab : (b.reg 1#5).toNat % 2 = 0)
    (ia : a.reg 10#5 = a.reg 2#5) (ib : b.reg 10#5 = b.reg 2#5)
    (oa : a.reg 11#5 = a.reg 2#5 + 288#64) (ob : b.reg 11#5 = b.reg 2#5 + 288#64)
    (ca : DoubleCode a) (cb : DoubleCode b)
    (pca : a.pc = doubleBase entry.pc) (pcb : b.pc = doubleBase entry.pc)
    (pa : pointValue a.mem (a.reg 2#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 2#5) = coordinates q)
    (same : Crypto.BlsG1Double.Standard.RISCV64.SamePublic a b) :
    ∃ x y events, Crypto.RISCV64.Linked.Replay (imagesAt entry) a events x ∧
      Crypto.RISCV64.Linked.Replay (imagesAt entry) b events y ∧
      pointValue x.mem (a.reg 2#5 + 288#64) = coordinates p.double ∧
      pointValue y.mem (b.reg 2#5 + 288#64) = coordinates q.double ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts a x ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts b y ∧
      (∀ addr, ¬(Crypto.BlsG1Double.Standard.RISCV64.scopeAt a).exclusive addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(Crypto.BlsG1Double.Standard.RISCV64.scopeAt b).exclusive addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = Crypto.BlsG1Double.Standard.RISCV64.traceBound := by
  let ra := double_workspace_resources a wa spa raa ia oa ca (double_canonical a ia pa)
  let rb := double_workspace_resources b wb spb rab ib ob cb (double_canonical b ib pb)
  let da := Crypto.BlsG1Double.Standard.RISCV64.clipped ra
  let db := Crypto.BlsG1Double.Standard.RISCV64.clipped rb
  let sa := Crypto.BlsG1Double.Standard.RISCV64.scopeAt a
  let sb := Crypto.BlsG1Double.Standard.RISCV64.scopeAt b
  obtain ⟨x, evA, pathA, traceA, valA, retA, statusA, frameA⟩ :=
    double_group_child entry a wa spa raa ia oa ca pca pa
  obtain ⟨y, evB, pathB, traceB, valB, retB, statusB, frameB⟩ :=
    double_group_child entry b wb spb rab ib ob cb pcb pb
  have sameView : Crypto.BlsG1Double.Standard.RISCV64.SamePublic da.cpu db.cpu := by
    change Crypto.BlsG1Double.Standard.RISCV64.SamePublic (view sa a) (view sb b)
    exact ⟨by simpa only [view_pc] using same.pc,
      by simpa only [view_register] using same.sp,
      by simpa only [view_register] using same.input,
      by simpa only [view_register] using same.result,
      by simpa only [view_register] using same.link⟩
  have equal : evA = evB := double_public_bases da db sameView traceA traceB
  rw [← equal] at pathB
  exact ⟨x,y,evA,pathA,pathB,valA,valB,retA,retB,frameA,frameB,Crypto.BlsG1Double.Standard.RISCV64.transcript_count traceA⟩

#print axioms double_group_pair
end Crypto.BlsG1Mul.Standard.RISCV64
