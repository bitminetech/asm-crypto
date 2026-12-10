import Proofs.BlsG1Mul.ARMStandardRound
import Proofs.BlsG1Mul.Scalar

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)

theorem loop_run (n : Nat) (bound : n < 256) {base : Word} {s : State} {p acc : G1 Fp} {k : Nat}
    (pc : s.pc = base+136#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 n)
    (work : Workspace s) (doubleCode : DoubleCode base s) (addCode : AddCode base s)
    (res : SelectionResources s) (current : pointValue s.mem s.sp = coordinates acc)
    (original : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (scalar : (readLimbs s.mem (s.readReg64 .x22)).value = k) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem s.sp = coordinates (Crypto.BlsG1Mul.run k p (n+1) acc) ∧
      out.sp = s.sp ∧ out.pc = base+316#64 ∧ out.status = .Running ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧
      Workspace out ∧ DoubleCode base out ∧ AddCode base out ∧ SelectionResources out ∧
      ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a := by
  induction n generalizing s acc with
  | zero =>
    let i : Fin 256 := ⟨0,by decide⟩
    obtain ⟨out,events,path,value,stack,next,liveOut,r19,r20,r21,r22,workOut,doubleOut,addOut,resOut,frame⟩ :=
      round_step i pc loaded live counter work doubleCode addCode res current original
    have bit : scalarBit s i = k.testBit 0 := by simp [scalarBit, scalar, i]
    refine ⟨out,events,path,?_,stack,?_,liveOut,r19,r20,r22,workOut,doubleOut,addOut,resOut,frame⟩
    · simpa only [Crypto.BlsG1Mul.run, Crypto.BlsG1Mul.round,bit] using value
    · simpa [i] using next
  | succ n ih =>
    let i : Fin 256 := ⟨n+1,bound⟩
    obtain ⟨mid,ev,path,value,stack,next,liveMid,r19,r20,r21,r22,workMid,doubleMid,addMid,resMid,frame⟩ :=
      round_step i pc loaded live counter work doubleCode addCode res current original
    have bit : scalarBit s i = k.testBit (n+1) := by simp [scalarBit, scalar, i]
    let accNext := Crypto.BlsG1Mul.round k (n+1) p acc
    have valueNext : pointValue mid.mem mid.sp = coordinates accNext := by
      rw [stack]; change pointValue mid.mem s.sp = coordinates (acc.double.add (if k.testBit (n+1) then p else G1.zero))
      rw [← bit]; exact value
    have nextPC : mid.pc = base+136#64 := by simpa [i] using next
    have count : mid.readReg64 .x21 = BitVec.ofNat 64 n := by
      rw [r21,counter]; have : n < 256 := by omega
      bv_omega
    have originalNext : pointValue mid.mem (mid.readReg64 .x20) = coordinates p := by
      rw [r20, input_point_stable res frame]; exact original
    have scalarNext : (readLimbs mid.mem (mid.readReg64 .x22)).value = k := by
      rw [r22, input_scalar_stable res frame]; exact scalar
    obtain ⟨out,evTail,pathTail,valTail,stackTail,pcTail,liveTail,r19Tail,r20Tail,r22Tail,
      workTail,doubleTail,addTail,resTail,frameTail⟩ := ih (by omega) nextPC (path.keeps_code loaded)
        liveMid count workMid doubleMid addMid resMid valueNext originalNext scalarNext
    have outside (a : Word) (away : ¬(activeStack s).Contains a) : out.mem.cells a = s.mem.cells a := by
      have region : activeStack mid = activeStack s := by simp [activeStack, stack]
      exact (frameTail a (by rwa [region])).trans (frame a away)
    refine ⟨out,ev++evTail,path.append pathTail,?_,stackTail.trans stack,pcTail,liveTail,
      r19Tail.trans r19,r20Tail.trans r20,r22Tail.trans r22,workTail,doubleTail,addTail,resTail,outside⟩
    rw [stack] at valTail
    exact valTail

#print axioms loop_run
end Crypto.BlsG1Mul.ARM64.Standard
