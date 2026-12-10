import Proofs.BlsG1Mul.ARMStandardPostDouble
import Proofs.BlsG1Mul.ARMStandardSelectPair
import Proofs.BlsG1Mul.ARMStandardRound
import Proofs.BlsG1Mul.ARMLatchScalar

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Crypto.BlsG1Mul.ARM64 (mulLatch afterMulLatch mulLatch_effect latch_scalar)
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)

structure RoundOutcome (base : Word) (s out : State) (i : Fin 256) (p acc : G1 Fp) : Prop where
  value : pointValue out.mem s.sp = coordinates (acc.double.add (if scalarBit s i then p else G1.zero))
  stack : out.sp = s.sp
  pc : out.pc = (if 0 < i.val then base+136#64 else base+316#64)
  live : out.status = .Running
  r19 : out.readReg64 .x19 = s.readReg64 .x19
  r20 : out.readReg64 .x20 = s.readReg64 .x20
  r21 : out.readReg64 .x21 = s.readReg64 .x21-1#64
  r22 : out.readReg64 .x22 = s.readReg64 .x22
  work : Workspace out
  doubleCode : DoubleCode base out
  addCode : AddCode base out
  resources : SelectionResources out
  frame : ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a

theorem after_select {base : Word} {s d out : State} {evD evA : List Crypto.ARM64.Imported.InstructionObservation}
    {p acc : G1 Fp} (i : Fin 256) (loaded : (program base).CodeLoaded s.mem)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (res : SelectionResources s)
    (post : PostDouble base s d evD i p acc)
    (select : SelectOutcome base (initZ d) out i p acc.double)
    (path : LinkedExecution base (initZ d) evA out) :
    LinkedExecution base s ((evD ++ decodedEvents initCode d) ++ evA ++ decodedEvents mulLatch out) (afterMulLatch out) ∧
      RoundOutcome base s (afterMulLatch out) i p acc := by
  let v := initZ d
  have prep := Child.prepared .add (base := base) (s := chosen v) (by rw [select.selection.pc,post.pc,BitVec.add_assoc]; rfl)
  have stack : out.sp = s.sp := (select.returned.stack.trans (prep.stack.trans select.selection.stack)).trans post.stack
  have atLatch : out.pc = base+308#64 := select.returned.returns.trans prep.link
  have regs := child_return_saved .add (chosen v) out select.returned
  have r19 := (regs.1.trans select.selection.output).trans post.r19
  have r20 := (regs.2.1.trans select.selection.point).trans post.r20
  have r21 := (regs.2.2.1.trans select.selection.index).trans post.r21
  have r22 := (regs.2.2.2.trans select.selection.scalar).trans post.r22
  have count : out.readReg64 .x21 = BitVec.ofNat 64 i.val := r21.trans counter
  have before := post.path.append path
  have lat := mulLatch_effect out i count
  have tail := outerLatch_replay i atLatch (before.keeps_code loaded) select.returned.live count
  have outside (a : Word) (away : ¬(activeStack s).Contains a) : out.mem.cells a = s.mem.cells a := by
    have region : activeStack v = activeStack s := by simp [activeStack,v,post.stack]
    exact (select.frame a (by rwa [region])).trans (post.frame a away)
  have region : activeStack out = activeStack s := by simp [activeStack,stack]
  have outsideNext (a : Word) (away : ¬(activeStack out).Contains a) : (afterMulLatch out).mem.cells a = out.mem.cells a := by rw [lat.mem]
  have frame (a : Word) (away : ¬(activeStack s).Contains a) : (afterMulLatch out).mem.cells a = s.mem.cells a := by
    rw [lat.mem]; exact outside a away
  have nextPC : (afterMulLatch out).pc = (if 0 < i.val then base+136#64 else base+316#64) := by
    rw [lat.pc,atLatch]; split <;> simp_all only <;> bv_omega
  have value : pointValue (afterMulLatch out).mem s.sp = coordinates (acc.double.add (if scalarBit s i then p else G1.zero)) := by
    rw [lat.mem]; have val := select.value; rw [post.stack,post.bit] at val; exact val
  have rr22 := latch_scalar out
  refine ⟨before.append tail,⟨value,lat.sp.trans stack,nextPC,lat.status.trans select.returned.live,
    lat.result.trans r19,lat.scalar.trans r20,?_,rr22.trans r22,select.work.after tail lat.sp,
    double_code_after tail lat.sp outsideNext select.doubleCode,add_code_after tail lat.sp outsideNext select.addCode,
    res.after (before.append tail) (lat.sp.trans stack) (lat.scalar.trans r20) (rr22.trans r22),frame⟩⟩
  rw [lat.counter,r21]

#print axioms after_select
end Crypto.BlsG1Mul.ARM64.Standard
