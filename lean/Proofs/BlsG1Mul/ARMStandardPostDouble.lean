import Proofs.BlsG1Mul.ARMStandardGroupSteps
import Proofs.BlsG1Mul.ARMStandardInitGrants
import Proofs.BlsG1Mul.ARMStandardInfinityResources
import Proofs.BlsG1Mul.ARMStandardReturnSaved

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (Fp G1)

structure DoubleOutcome (base : Word) (s out : State) : Prop where
  value : Crypto.BlsG1Double.pointValue out.mem (s.sp+288#64) =
    Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint s.mem s.sp)
  returned : Crypto.BlsG1Double.ARM64.ReturnFacts (Child.double.entered s) out
  work : Workspace out
  doubleCode : DoubleCode base out
  addCode : AddCode base out
  frame : ∀ p, ¬(activeStack s).Contains p → out.mem.cells p = s.mem.cells p

structure PostDouble (base : Word) (s d : State) (events : List Crypto.ARM64.Imported.InstructionObservation)
    (i : Fin 256) (p acc : G1 Fp) : Prop where
  path : LinkedExecution base s (events ++ decodedEvents initCode d) (initZ d)
  stack : (initZ d).sp = s.sp
  pc : (initZ d).pc = base+236#64
  live : (initZ d).status = .Running
  r19 : (initZ d).readReg64 .x19 = s.readReg64 .x19
  r20 : (initZ d).readReg64 .x20 = s.readReg64 .x20
  r21 : (initZ d).readReg64 .x21 = s.readReg64 .x21
  r22 : (initZ d).readReg64 .x22 = s.readReg64 .x22
  work : Workspace (initZ d)
  doubleCode : DoubleCode base (initZ d)
  addCode : AddCode base (initZ d)
  resources : SelectionResources (initZ d)
  value : pointValue (initZ d).mem ((initZ d).sp+288#64) = coordinates acc.double
  original : pointValue (initZ d).mem ((initZ d).readReg64 .x20) = coordinates p
  infinity : pointValue (initZ d).mem ((initZ d).sp+144#64) = coordinates (G1.zero : G1 Fp)
  bit : scalarBit (initZ d) i = scalarBit s i
  frame : ∀ a, ¬(activeStack s).Contains a → (initZ d).mem.cells a = s.mem.cells a
  grants : InitGrants d

theorem post_double {base : Word} {s d : State} {events : List Crypto.ARM64.Imported.InstructionObservation}
    {p acc : G1 Fp} (i : Fin 256) (pc : s.pc = base+136#64)
    (loaded : (program base).CodeLoaded s.mem) (path : LinkedExecution base s events d)
    (res : SelectionResources s) (original : pointValue s.mem (s.readReg64 .x20) = coordinates p)
    (result : DoubleOutcome base s d) (value : pointValue d.mem (s.sp+288#64) = coordinates acc.double) :
    PostDouble base s d events i p acc := by
  have prep := Child.prepared .double pc
  have stackD : d.sp = s.sp := result.returned.stack.trans prep.stack
  have pcD : d.pc = base+148#64 := result.returned.returns.trans prep.link
  have regsD := child_return_saved .double s d result.returned
  have resD := res.after path stackD regsD.2.1 regsD.2.2.2
  have grants := init_grants pcD (path.keeps_code loaded) result.returned.live result.work result.addCode
  have initPath := init_replay pcD (path.keeps_code loaded) result.returned.live grants
  obtain ⟨_,_,valI,accI,tempI,spI,pcI,liveI,r19I,r20I,r21I,r22I,workI,doubleI,addI,resI,frameI⟩ :=
    infinity_resources pcD (path.keeps_code loaded) result.returned.live result.work result.addCode result.doubleCode resD
  have originalD : pointValue d.mem (d.readReg64 .x20) = coordinates p := by
    rw [regsD.2.1,input_point_stable res result.frame]; exact original
  have originalI : pointValue (initZ d).mem ((initZ d).readReg64 .x20) = coordinates p := by
    rw [r20I,input_point_stable resD frameI]; exact originalD
  have accValue : pointValue (initZ d).mem ((initZ d).sp+288#64) = coordinates acc.double := by
    rw [spI,tempI,stackD]; exact value
  have infinity : pointValue (initZ d).mem ((initZ d).sp+144#64) = coordinates (G1.zero : G1 Fp) := by rw [spI]; exact valI
  have bit := (scalar_bit_stable resD r22I frameI i).trans (scalar_bit_stable res regsD.2.2.2 result.frame i)
  have frame (a : Word) (away : ¬(activeStack s).Contains a) : (initZ d).mem.cells a = s.mem.cells a := by
    have region : activeStack d = activeStack s := by simp [activeStack,stackD]
    exact (frameI a (by rwa [region])).trans (result.frame a away)
  exact ⟨path.append initPath,spI.trans stackD,pcI,liveI,r19I.trans regsD.1,r20I.trans regsD.2.1,
    r21I.trans regsD.2.2.1,r22I.trans regsD.2.2.2,workI,doubleI,addI,resI,accValue,originalI,infinity,bit,frame,grants⟩

#print axioms post_double
end Crypto.BlsG1Mul.ARM64.Standard
