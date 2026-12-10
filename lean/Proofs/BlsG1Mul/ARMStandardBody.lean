import Proofs.BlsG1Mul.ARMStandardLoop
import Proofs.BlsG1Mul.ARMStandardFinish

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

theorem body {base : Word} {s : State} {p : G1 Fp} {k : Nat}
    (pc : s.pc = base+136#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = 255#64)
    (work : Workspace s) (doubleCode : DoubleCode base s) (addCode : AddCode base s)
    (res : SelectionResources s) (output : OutputResources base s)
    (current : pointValue s.mem s.sp = coordinates (G1.zero : G1 Fp))
    (original : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (scalar : (readLimbs s.mem (s.readReg64 .x22)).value = k) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem (s.readReg64 .x19) = coordinates (Crypto.BlsG1Mul.reference k p) ∧
      out.sp = s.sp ∧ out.pc = base+420#64 ∧ out.status = .Running ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧
      ∀ a, ¬(activeStack s).Contains a → ¬(outputRegion s).Contains a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨mid,ev,path,value,stack,next,liveMid,r19,r20,r22,workMid,doubleMid,addMid,resMid,frame⟩ :=
    loop_run 255 (by decide) pc loaded live counter work doubleCode addCode res current original scalar
  have point : pointValue mid.mem mid.sp = coordinates (Crypto.BlsG1Mul.run k p 256 G1.zero) := by
    rw [stack]; exact value
  have outRes := output.after path stack r19
  obtain ⟨out,evFinish,pathFinish,valueFinish,stackFinish,pcFinish,liveFinish,r19Finish,r20Finish,r21Finish,r22Finish,frameFinish⟩ :=
    finish next (path.keeps_code loaded) liveMid workMid addMid outRes point
  have outside (a : Word) (awayStack : ¬(activeStack s).Contains a)
      (awayOut : ¬(outputRegion s).Contains a) : out.mem.cells a = s.mem.cells a := by
    have region : activeStack mid = activeStack s := by simp [activeStack,stack]
    have target : outputRegion mid = outputRegion s := by simp [outputRegion,r19]
    exact (frameFinish a (by rwa [region]) (by rwa [target])).trans (frame a awayStack)
  refine ⟨out,ev++evFinish,path.append pathFinish,?_,stackFinish.trans stack,pcFinish,liveFinish,
    r19Finish.trans r19,r20Finish.trans r20,r22Finish.trans r22,outside⟩
  rw [r19] at valueFinish
  exact valueFinish

#print axioms body
end Crypto.BlsG1Mul.ARM64.Standard
