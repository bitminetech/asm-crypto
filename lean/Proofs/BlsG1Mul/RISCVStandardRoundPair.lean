import Proofs.BlsG1Mul.RISCVStandardDoublePhasePair
import Proofs.BlsG1Mul.RISCVStandardCopyPublic
import Proofs.BlsG1Mul.RISCVStandardSelectAddPair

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

structure AfterDouble (entry start mid : CPU) (p acc : G1 Fp) : Prop where
  rights : WorkspaceRights mid
  code : CodeState entry mid
  selection : SelectionResources mid
  literal : LiteralResources mid
  aligned : (mid.reg 2#5).toNat % 16 = 0
  original : pointValue mid.mem (mid.reg 20#5) = coordinates p
  temp : pointValue mid.mem (mid.reg 2#5 + 288#64) = coordinates acc.double

theorem after_double (entry s t : CPU) {p acc : G1 Fp} {events}
    (path : Replay (imagesAt entry) s events t) (regs : LoopRegisters s t)
    (val : pointValue t.mem (s.reg 2#5 + 288#64) = coordinates acc.double)
    (frame : ∀ addr, ¬(activeStack s).Contains addr → t.mem.cells addr = s.mem.cells addr)
    (rights : WorkspaceRights s) (code : CodeState entry s) (selection : SelectionResources s)
    (literal : LiteralResources s) (aligned : (s.reg 2#5).toNat % 16 = 0)
    (original : pointValue s.mem (s.reg 20#5) = coordinates p) :
    AfterDouble entry s t p acc := by
  have inp := selection_inputs_preserved s t regs selection frame
  exact ⟨workspace_rights_preserved entry s t path rights regs.stack,
    code_state_preserved entry s t path regs.stack frame code,
    selection_resources_preserved entry s t path regs selection,
    literal_resources_preserved entry s t path regs frame literal,
    by rw [regs.stack]; exact aligned, inp.1.trans original,
    by rw [regs.stack]; exact val⟩

theorem round_body_pair (entry a b : CPU) {p q x y : G1 Fp} (i : Fin 256)
    (pca : a.pc = entry.pc + 78#64) (pcb : b.pc = entry.pc + 78#64)
    (ia : a.reg 19#5 = BitVec.ofNat 64 i.val) (ib : b.reg 19#5 = BitVec.ofNat 64 i.val)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (ra : SelectionResources a) (rb : SelectionResources b)
    (la : LiteralResources a) (lb : LiteralResources b)
    (pa : pointValue a.mem (a.reg 20#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 20#5) = coordinates q)
    (xa : pointValue a.mem (a.reg 2#5) = coordinates x)
    (yb : pointValue b.mem (b.reg 2#5) = coordinates y)
    (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameScalar : a.reg 18#5 = b.reg 18#5)
    (samePoint : a.reg 20#5 = b.reg 20#5)
    (sameLiteral : a.reg 21#5 = b.reg 21#5) :
    ∃ outA outB events, Replay (imagesAt entry) a events outA ∧ Replay (imagesAt entry) b events outB ∧
      outA.pc = entry.pc + 188#64 ∧ outB.pc = entry.pc + 188#64 ∧
      LoopRegisters a outA ∧ LoopRegisters b outB ∧
      pointValue outA.mem (outA.reg 2#5) = coordinates (Crypto.BlsG1Mul.round (readLimbs a.mem (a.reg 18#5)).value i.val p x) ∧
      pointValue outB.mem (outB.reg 2#5) = coordinates (Crypto.BlsG1Mul.round (readLimbs b.mem (b.reg 18#5)).value i.val q y) ∧
      (∀ addr, ¬(activeStack a).Contains addr → outA.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → outB.mem.cells addr = b.mem.cells addr) ∧
      events.length = bodyCount := by
  obtain ⟨da,db,evD,pathDA,pathDB,pcDA,pcDB,regsDA,regsDB,valDA,valDB,frameDA,frameDB,lenD⟩ :=
    double_phase_pair entry a b pca pcb wa wb spa spb ca cb xa yb sameSP
  have aa := after_double entry a da pathDA regsDA valDA frameDA wa ca ra la spa pa
  have ab := after_double entry b db pathDB regsDB valDB frameDB wb cb rb lb spb pb
  obtain ⟨pathCA,pcCA,regsCA,zeroCA,tempCA,rightsCA,codeCA,resCA,litCA,frameCA⟩ :=
    copy_phase_exact entry da pcDA aa.rights aa.aligned aa.code aa.selection aa.literal aa.temp
  obtain ⟨pathCB,pcCB,regsCB,zeroCB,tempCB,rightsCB,codeCB,resCB,litCB,frameCB⟩ :=
    copy_phase_exact entry db pcDB ab.rights ab.aligned ab.code ab.selection ab.literal ab.temp
  let ma := copiedInfinity da
  let mb := copiedInfinity db
  have daSP : da.reg 2#5 = db.reg 2#5 := regsDA.stack.trans (sameSP.trans regsDB.stack.symm)
  have daLit : da.reg 21#5 = db.reg 21#5 := regsDA.literal.trans (sameLiteral.trans regsDB.literal.symm)
  have copyEq := copy_phase_public (pcDA.trans pcDB.symm) daSP daLit
  have maSP : ma.reg 2#5 = mb.reg 2#5 := regsCA.stack.trans (daSP.trans regsCB.stack.symm)
  have maScalar : ma.reg 18#5 = mb.reg 18#5 :=
    regsCA.scalar.trans (regsDA.scalar.trans (sameScalar.trans (regsDB.scalar.symm.trans regsCB.scalar.symm)))
  have maPoint : ma.reg 20#5 = mb.reg 20#5 :=
    regsCA.point.trans (regsDA.point.trans (samePoint.trans (regsDB.point.symm.trans regsCB.point.symm)))
  have alignedA : (ma.reg 2#5).toNat % 16 = 0 := by rw [regsCA.stack]; exact aa.aligned
  have alignedB : (mb.reg 2#5).toNat % 16 = 0 := by rw [regsCB.stack]; exact ab.aligned
  have indexA : ma.reg 19#5 = BitVec.ofNat 64 i.val := regsCA.index.trans (regsDA.index.trans ia)
  have indexB : mb.reg 19#5 = BitVec.ofNat 64 i.val := regsCB.index.trans (regsDB.index.trans ib)
  have inputsA := selection_inputs_preserved da ma regsCA aa.selection frameCA
  have inputsB := selection_inputs_preserved db mb regsCB ab.selection frameCB
  obtain ⟨outA,outB,evS,pathSA,pathSB,pcSA,pcSB,regsSA,regsSB,valueA,valueB,frameSA,frameSB,lenS⟩ :=
    select_add_pair entry ma mb i pcCA pcCB indexA indexB rightsCA rightsCB alignedA alignedB codeCA codeCB resCA resCB
      (inputsA.1.trans aa.original) (inputsB.1.trans ab.original) zeroCA zeroCB tempCA tempCB maSP maScalar maPoint
  have combinedA : LoopRegisters a outA :=
    ⟨regsSA.stack.trans (regsCA.stack.trans regsDA.stack), regsSA.result.trans (regsCA.result.trans regsDA.result),
      regsSA.scalar.trans (regsCA.scalar.trans regsDA.scalar), regsSA.index.trans (regsCA.index.trans regsDA.index),
      regsSA.point.trans (regsCA.point.trans regsDA.point), regsSA.literal.trans (regsCA.literal.trans regsDA.literal)⟩
  have combinedB : LoopRegisters b outB :=
    ⟨regsSB.stack.trans (regsCB.stack.trans regsDB.stack), regsSB.result.trans (regsCB.result.trans regsDB.result),
      regsSB.scalar.trans (regsCB.scalar.trans regsDB.scalar), regsSB.index.trans (regsCB.index.trans regsDB.index),
      regsSB.point.trans (regsCB.point.trans regsDB.point), regsSB.literal.trans (regsCB.literal.trans regsDB.literal)⟩
  have frameA (addr) (away : ¬(activeStack a).Contains addr) : outA.mem.cells addr = a.mem.cells addr := by
    have one : activeStack da = activeStack a := by unfold activeStack; rw [regsDA.stack]
    have two : activeStack ma = activeStack a := by unfold activeStack; rw [regsCA.stack, regsDA.stack]
    exact (frameSA addr (by rwa [two])).trans ((frameCA addr (by rwa [one])).trans (frameDA addr away))
  have frameB (addr) (away : ¬(activeStack b).Contains addr) : outB.mem.cells addr = b.mem.cells addr := by
    have one : activeStack db = activeStack b := by unfold activeStack; rw [regsDB.stack]
    have two : activeStack mb = activeStack b := by unfold activeStack; rw [regsCB.stack, regsDB.stack]
    exact (frameSB addr (by rwa [two])).trans ((frameCB addr (by rwa [one])).trans (frameDB addr away))
  have scalarA := inputsA.2.trans (selection_inputs_preserved a da regsDA ra frameDA).2
  have scalarB := inputsB.2.trans (selection_inputs_preserved b db regsDB rb frameDB).2
  refine ⟨outA,outB,evD ++ _ ++ evS,(pathDA.append pathCA).append pathSA,?_,pcSA,pcSB,combinedA,combinedB,?_,?_,frameA,frameB,?_⟩
  · rw [copyEq]; exact (pathDB.append pathCB).append pathSB
  · rw [scalarA] at valueA; exact valueA
  · rw [scalarB] at valueB; exact valueB
  · simp only [bodyCount, List.length_append, observations_count, copy_count, lenD, lenS]

#print axioms round_body_pair
end Crypto.BlsG1Mul.Standard.RISCV64
