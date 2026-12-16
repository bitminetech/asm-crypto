import Proofs.KzgExtendedCells.ARMSwap
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {a : Call base} {env : Ambient a} {b : Call base} {other : Ambient b} {u out : State} {k : Nat} {es f : Trace}

theorem encoding_pair {v : State} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Transformed base a.cpu u) (right : Transformed base b.cpu v) :
    ∃ events x y, Checked a env (k + 1 + 8192 * iterationBound) events x ∧
      Checked b other (k + 1 + 8192 * iterationBound) events y ∧
      Loop base a.cpu x 8192 ∧ Loop base b.cpu y 8192 := by
  obtain ⟨entryA,enterA,startA⟩ := Transformed.beginLoop (tick := es.length) a.ready env.memory left
  obtain ⟨entryB,enterB,startB⟩ := Transformed.beginLoop (tick := es.length) b.ready other.memory right
  have equalTrace : initTrace base (localStack a.cpu) = initTrace base (localStack b.cpu) := by simp only [localStack,shared.stack]
  rw [←equalTrace] at enterB
  have pathA := p.step enterA (j := 1) rfl
  have pathB := q.step enterB (j := 1) rfl
  let tick := (es ++ initTrace base (localStack a.cpu)).length
  have arr : poly a.cpu = poly b.cpu := by simp only [poly,shared.destination]
  have dst : output a.cpu = output b.cpu := by simp only [output,shared.outputPtr]
  obtain ⟨obs,x,y,sa,sb,lastA,lastB⟩ :=
    sweep_pair (c := a.ready) (d := b.ready) (env := env.memory) (e := other.memory)
      a.encoder b.encoder shared.stack arr dst 8192 (i := 0) rfl tick env.fpcr other.fpcr

      startA startB
  exact ⟨_,x,y,pathA.end_loop sa,pathB.end_loop sb,lastA,lastB⟩

def Execution {base : Word} (a : Call base) (env : Ambient a) (events : Trace) (out : State) : Prop :=
  ∃ es f u, events = es ++ f ∧ History a env es u ∧ Loop base a.cpu u 8192 ∧
    FramedPhase env.memory env.fpcr es.length u f out

theorem finish_pair {v : State} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Loop base a.cpu u 8192) (right : Loop base b.cpu v 8192) :
    ∃ events x y, Checked a env (k + finishBound) events x ∧
      Checked b other (k + finishBound) events y ∧
      Result base a.cpu x ∧ Result base b.cpu y ∧
      Execution a env events x ∧ Execution b other events y := by
  have pcA : u.pc = base + 164#64 := left.pc
  have pcB : v.pc = base + 164#64 := right.pc
  obtain ⟨x,fa,endA⟩ := left.payload.stable.finish a.ready env.memory es.length pcA
  obtain ⟨y,fb,endB⟩ := right.payload.stable.finish b.ready other.memory es.length pcB
  have same : fa = fb := by rw [endA.trace,endB.trace,localStack,localStack,shared.stack,shared.link]
  subst fb
  obtain ⟨ca,ra⟩ := p.finish left endA
  obtain ⟨cb,rb⟩ := q.finish right endB
  exact ⟨_,x,y,ca,cb,ra,rb,
    ⟨es,fa,u,rfl,p.path,left,lift_schedule endA.scheduled _⟩,
    ⟨es,fa,v,rfl,q.path,right,lift_schedule endB.scheduled _⟩⟩

def budget (k : Nat) :=
  k + 5 + Fft.ARM64.instructionBound 13 + 4 + (Crypto.KzgBitReversal.ARM64.stepBound 13 32) +
    1 + 8192 * iterationBound + finishBound

theorem complete_pair {v : State} (shared : PublicCall a b)
    (p : Checked a env k es u) (q : Checked b other k es v)
    (left : Prepared base a.cpu u) (right : Prepared base b.cpu v) :
    ∃ events x y, Checked a env (budget k) events x ∧
      Checked b other (budget k) events y ∧
      Result base a.cpu x ∧ Result base b.cpu y ∧
      Execution a env events x ∧ Execution b other events y := by
  obtain ⟨_,_,_,a1,b1,r1,s1⟩ := fft_pair shared p q left right
  obtain ⟨_,_,_,a2,b2,r2,s2⟩ := reverse_pair shared a1 b1 r1 s1
  obtain ⟨_,_,_,a3,b3,r3,s3⟩ := encoding_pair shared a2 b2 r2 s2
  exact finish_pair shared a3 b3 r3 s3

def stepBound := budget (startBound + Crypto.Kzg.RootsOfUnity.Qualified.ARM64.stepBound 8192)

end Crypto.Kzg.ExtendedCells.ARM64
