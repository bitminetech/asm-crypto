import Proofs.BlsG1Mul.RISCVStandardChildCounts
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

theorem add_group_pair (entry a b : CPU) {p q r u : G1 Fp}
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (raa : (a.reg 1#5).toNat % 2 = 0) (rab : (b.reg 1#5).toNat % 2 = 0)
    (fa : a.reg 10#5 = a.reg 2#5 + 288#64) (fb : b.reg 10#5 = b.reg 2#5 + 288#64)
    (sa : a.reg 11#5 = a.reg 2#5 + 144#64) (sb : b.reg 11#5 = b.reg 2#5 + 144#64)
    (oa : a.reg 12#5 = a.reg 2#5) (ob : b.reg 12#5 = b.reg 2#5)
    (ca : AddCode a) (cb : AddCode b)
    (pca : a.pc = addBase entry.pc) (pcb : b.pc = addBase entry.pc)
    (pa : pointValue a.mem (a.reg 2#5 + 288#64) = coordinates p)
    (qa : pointValue a.mem (a.reg 2#5 + 144#64) = coordinates q)
    (pb : pointValue b.mem (b.reg 2#5 + 288#64) = coordinates r)
    (qb : pointValue b.mem (b.reg 2#5 + 144#64) = coordinates u)
    (same : Crypto.BlsG1Add.Standard.RISCV64.SamePublic a b) :
    ∃ x y events, Crypto.RISCV64.Linked.Replay (imagesAt entry) a events x ∧
      Crypto.RISCV64.Linked.Replay (imagesAt entry) b events y ∧
      pointValue x.mem (a.reg 2#5) = coordinates (p.add q) ∧
      pointValue y.mem (b.reg 2#5) = coordinates (r.add u) ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts a x ∧
      Crypto.BlsG1Double.Standard.RISCV64.ReturnFacts b y ∧
      (∀ addr, ¬(Crypto.BlsG1Add.Standard.RISCV64.scopeAt a).exclusive addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(Crypto.BlsG1Add.Standard.RISCV64.scopeAt b).exclusive addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = Crypto.BlsG1Add.Standard.RISCV64.scalarAddCount := by
  let ra := add_workspace_resources a wa spa raa fa sa oa ca (add_canonical a fa sa pa qa)
  let rb := add_workspace_resources b wb spb rab fb sb ob cb (add_canonical b fb sb pb qb)
  let da := Crypto.BlsG1Add.Standard.RISCV64.clipped ra
  let db := Crypto.BlsG1Add.Standard.RISCV64.clipped rb
  let scopeA := Crypto.BlsG1Add.Standard.RISCV64.scopeAt a
  let scopeB := Crypto.BlsG1Add.Standard.RISCV64.scopeAt b
  obtain ⟨x, evA, pathA, traceA, valA, retA, statusA, frameA⟩ :=
    add_group_child entry a wa spa raa fa sa oa ca pca pa qa
  obtain ⟨y, evB, pathB, traceB, valB, retB, statusB, frameB⟩ :=
    add_group_child entry b wb spb rab fb sb ob cb pcb pb qb
  have sameView : Crypto.BlsG1Add.Standard.RISCV64.SamePublic da.cpu db.cpu := by
    change Crypto.BlsG1Add.Standard.RISCV64.SamePublic (view scopeA a) (view scopeB b)
    exact ⟨by simpa only [view_pc] using same.pc,
      by simpa only [view_register] using same.sp,
      by simpa only [view_register] using same.first,
      by simpa only [view_register] using same.second,
      by simpa only [view_register] using same.result,
      by simpa only [view_register] using same.link⟩
  have equal : evA = evB := add_public_bases da db sameView traceA traceB
  rw [← equal] at pathB
  exact ⟨x,y,evA,pathA,pathB,valA,valB,retA,retB,frameA,frameB,Crypto.BlsG1Add.Standard.RISCV64.scalar_add_count traceA⟩

#print axioms add_group_pair
end Crypto.BlsG1Mul.Standard.RISCV64
