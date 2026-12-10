import Proofs.BlsG1Mul.ARMStandardPostDouble
import Proofs.BlsG1Mul.ARMStandardSelectAdd

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open EthLib.Cryptography.Bls (Fp G1)

theorem round_body {base : Word} {s : State} {p acc : G1 Fp} (i : Fin 256)
    (pc : s.pc = base+136#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (work : Workspace s) (doubleCode : DoubleCode base s) (addCode : AddCode base s)
    (res : SelectionResources s) (current : pointValue s.mem s.sp = coordinates acc)
    (original : pointValue s.mem (s.readReg64 .x20) = coordinates p) :
    ∃ out events, LinkedExecution base s events out ∧
      pointValue out.mem s.sp = coordinates (acc.double.add (if scalarBit s i then p else G1.zero)) ∧
      out.sp = s.sp ∧ out.pc = base+308#64 ∧ out.status = .Running ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      Workspace out ∧ DoubleCode base out ∧ AddCode base out ∧ SelectionResources out ∧
      ∀ a, ¬(activeStack s).Contains a → out.mem.cells a = s.mem.cells a := by
  obtain ⟨d,evD,pathD,valD,retD,workD,doubleD,addD,frameD⟩ := double_group pc loaded live doubleCode addCode work current
  have outcome : DoubleOutcome base s d := ⟨by simpa only [Crypto.BlsG1Double.reference, (Crypto.BlsG1Mul.decoded_point current).2] using valD,retD,workD,doubleD,addD,frameD⟩
  have post := post_double i pc loaded pathD res original outcome valD
  let t := initZ d
  have index : t.readReg64 .x21 = BitVec.ofNat 64 i.val := post.r21.trans counter
  obtain ⟨out,evA,pathA,valA,retA,sel,workA,doubleA,addA,frameA⟩ :=
    select_add i post.pc (post.path.keeps_code loaded) post.live index post.work post.doubleCode post.addCode post.resources post.value post.original post.infinity
  have prepA := Child.prepared .add (base := base) (s := chosen t) (by rw [sel.pc,post.pc,BitVec.add_assoc]; rfl)
  have spA : out.sp = t.sp := retA.stack.trans (prepA.stack.trans sel.stack)
  have pcA : out.pc = base+308#64 := retA.returns.trans prepA.link
  have regsA := child_return_saved .add (chosen t) out retA
  have r19A := regsA.1.trans sel.output
  have r20A := regsA.2.1.trans sel.point
  have r21A := regsA.2.2.1.trans sel.index
  have r22A := regsA.2.2.2.trans sel.scalar
  have outside (a : Word) (away : ¬(activeStack s).Contains a) : out.mem.cells a = s.mem.cells a := by
    have eqI : activeStack t = activeStack s := by have st : t.sp = s.sp := post.stack; simp [activeStack,st]
    exact (frameA a (by rwa [eqI])).trans (post.frame a away)
  have path := post.path.append pathA
  have stack : out.sp = s.sp := spA.trans post.stack
  have r20 : out.readReg64 .x20 = s.readReg64 .x20 := r20A.trans post.r20
  have r22 : out.readReg64 .x22 = s.readReg64 .x22 := r22A.trans post.r22
  refine ⟨out,_,path,?_,stack,pcA,retA.live,r19A.trans post.r19,r20,r21A.trans post.r21,r22,
    workA,doubleA,addA,res.after path stack r20 r22,outside⟩
  change pointValue out.mem t.sp = coordinates (acc.double.add (if scalarBit t i then p else G1.zero)) at valA
  rw [post.stack,post.bit] at valA
  exact valA

#print axioms round_body
end Crypto.BlsG1Mul.ARM64.Standard
