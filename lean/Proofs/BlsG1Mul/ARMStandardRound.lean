import Proofs.BlsG1Mul.ARMStandardRoundBody
import Proofs.BlsG1Mul.ARMLatchScalar

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Crypto.BlsG1Mul.ARM64 (mulLatch afterMulLatch mulLatch_effect latch_scalar)
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)

private theorem latch_checked :
    Crypto.Poly1305.ARM64.checkStraightLine program 308 mulLatch = true := by decide +kernel

theorem outerLatch_replay {base : Word} {s : State} (i : Fin 256)
    (pc : s.pc = base + 308#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    LinkedExecution base s (decodedEvents mulLatch s) (afterMulLatch s) := by
  exact fragment latch_checked pc loaded ((mulLatch_effect s i counter).status.trans live)

theorem round_step {base : Word} {s : State} {p acc : G1 Fp} (i : Fin 256)
    (pc : s.pc = base+136#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (work : Workspace s) (doubleCode : DoubleCode base s) (addCode : AddCode base s)
    (res : SelectionResources s) (current : pointValue s.mem s.sp = coordinates acc)
    (original : pointValue s.mem (s.readReg64 .x20) = coordinates p) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem s.sp = coordinates (acc.double.add (if scalarBit s i then p else G1.zero)) ∧
      out.sp = s.sp ∧ out.pc = (if 0 < i.val then base+136#64 else base+316#64) ∧ out.status = .Running ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21-1#64 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      Workspace out ∧ DoubleCode base out ∧ AddCode base out ∧ SelectionResources out ∧
      ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨mid,ev,path,value,stack,atLatch,liveMid,r19,r20,r21,r22,workMid,doubleMid,addMid,resMid,frame⟩ :=
    round_body i pc loaded live counter work doubleCode addCode res current original
  have count : mid.readReg64 .x21 = BitVec.ofNat 64 i.val := r21.trans counter
  have lat := mulLatch_effect mid i count
  have tail := outerLatch_replay i atLatch (path.keeps_code loaded) liveMid count
  let out := afterMulLatch mid
  have scalar : out.readReg64 .x22 = mid.readReg64 .x22 := latch_scalar mid
  have outsideMid (a : Word) (_ : ¬(activeStack mid).Contains a) : out.mem.cells a = mid.mem.cells a := by rw [lat.mem]
  have outside (a : Word) (away : ¬(activeStack s).Contains a) : out.mem.cells a = s.mem.cells a := by
    rw [lat.mem]; exact frame a away
  have next : out.pc = (if 0 < i.val then base+136#64 else base+316#64) := by
    rw [lat.pc,atLatch]; split <;> simp_all only <;> bv_omega
  have val : pointValue out.mem s.sp = coordinates (acc.double.add (if scalarBit s i then p else G1.zero)) := by
    rw [lat.mem]; exact value
  exact ⟨out,ev ++ decodedEvents mulLatch mid,path.append tail,val,lat.sp.trans stack,next,lat.status.trans liveMid,
    lat.result.trans r19,lat.scalar.trans r20,by rw [lat.counter,r21],scalar.trans r22,
    workMid.after tail lat.sp,double_code_after tail lat.sp outsideMid doubleMid,
    add_code_after tail lat.sp outsideMid addMid,resMid.after tail lat.sp lat.scalar scalar,outside⟩

#print axioms round_step
end Crypto.BlsG1Mul.ARM64.Standard
