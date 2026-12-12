import Proofs.KzgRootsOfUnity.Qualified.ARMLoopInputs
import Proofs.KzgRootsOfUnity.Qualified.ARMPureTrace
import Proofs.KzgFrMul.ARMTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)

def SameLoopInputs (s t : State) : Prop :=
  s.sp = t.sp ∧ s.readReg64 .x19 = t.readReg64 .x19

theorem compare_events {base : Word} {s t : State} {order i : Nat} (a : LoopInputs base s order i)
    (b : LoopInputs base t order i) (stack : s.sp = t.sp) :
    decodedEvents [compareIndex, branchFinished] s = decodedEvents [compareIndex, branchFinished] t := by
  have pc := a.location.trans b.location.symm
  have nextPc := (compare_address a.location a.publicOrder a.index a.bound a.machineBound).trans
    (compare_address b.location b.publicOrder b.index b.bound b.machineBound).symm
  have nextStack (u : State) : (afterCompare u).sp = u.sp := by rw [compare_effect]; rfl
  simp only [decodedEvents, List.cons.injEq, and_true]
  constructor
  · change (⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ : InstructionObservation) =
      ⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩
    rw [pc, stack]
  · change (⟨s.pc + 4#64, (afterCompare s).pc, s.sp, (afterCompare s).sp, []⟩ : InstructionObservation) =
      ⟨t.pc + 4#64, (afterCompare t).pc, t.sp, (afterCompare t).sp, []⟩
    rw [pc, nextPc, nextStack, nextStack, stack]

private theorem argument_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    productCallTrace s = productCallTrace t := by
  obtain ⟨_, _, _, apc, _, asp, _⟩ := arguments_effect s
  obtain ⟨_, _, _, bpc, _, bsp, _⟩ := arguments_effect t
  have branch := call_observation_public (s := runDecoded loopArguments s) (t := runDecoded loopArguments t)
    (BitVec.ofInt 64 (arm64MultiplyDelta - arm64MultiplyCall))
    (apc.trans ((congrArg (· + 12#64) pc).trans bpc.symm)) (asp.trans (stack.trans bsp.symm))
  unfold productCallTrace multiplyCall
  rw [loop_argument_events pc stack, branch]

private theorem product_public {s t : State} {i : Nat} (positive : 0 < i) (fits : i ≤ 2 ^ 32)
    (aIndex : s.readReg64 .x21 = BitVec.ofNat 64 i) (bIndex : t.readReg64 .x21 = BitVec.ofNat 64 i)
    (same : SameLoopInputs s t) (pc : (calledProduct s).pc = (calledProduct t).pc)
    (link : (calledProduct s).readReg64 .lr = (calledProduct t).readReg64 .lr) :
    PublicRegisters (Crypto.Kzg.FrMul.ARM64.publicArgs false) (calledProduct s) (calledProduct t) := by
  obtain ⟨a0, a1, a2, _, asp, _⟩ := product_registers s i positive fits aIndex
  obtain ⟨b0, b1, b2, _, bsp, _⟩ := product_registers t i positive fits bIndex
  refine ⟨pc, asp.trans (same.1.trans bsp.symm), ?_⟩
  intro r used
  simp [Crypto.Kzg.FrMul.ARM64.publicArgs] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact a1.trans ((congrArg (fun ptr => (element ptr (i - 1)).base) same.2).trans b1.symm)
  · exact a2.trans ((congrArg (· + 32#64) same.1).trans b2.symm)
  · exact a0.trans ((congrArg (fun ptr => (element ptr i).base) same.2).trans b0.symm)
  · exact link

set_option maxHeartbeats 1200000 in
theorem iteration_paired {base : Word} {s t : State} {order i : Nat}
    (a : LoopInputs base s order i) (b : LoopInputs base t order i) (more : i < order)
    (same : SameLoopInputs s t)
    (aStep : IterationFacts base s (iterationResult s) order i)
    (bStep : IterationFacts base t (iterationResult t) order i) :
    ∃ events, events.length = 227 ∧ LinkedExecution (imageAt base) s events (iterationResult s) ∧
      LinkedExecution (imageAt base) t events (iterationResult t) := by
  have aCmp := compare_path a.location a.rootCode a.live
  have bCmp := compare_path b.location b.rootCode b.live
  have aPc := compare_address a.location a.publicOrder a.index a.bound a.machineBound
  have bPc := compare_address b.location b.publicOrder b.index b.bound b.machineBound
  rw [if_neg (by omega : i ≠ order)] at aPc bPc
  have live (u : State) : (afterCompare u).status = u.status := by rw [compare_effect]; rfl
  have stack (u : State) : (afterCompare u).sp = u.sp := by rw [compare_effect]; rfl
  obtain ⟨aArg, aCall, aLink⟩ := product_entry aPc (aCmp.keeps_code a.rootCode) ((live s).trans a.live)
  obtain ⟨bArg, bCall, bLink⟩ := product_entry bPc (bCmp.keeps_code b.rootCode) ((live t).trans b.live)
  obtain ⟨aEvents, aReplay⟩ := aStep.nativeTrace
  obtain ⟨bEvents, bReplay⟩ := bStep.nativeTrace
  have agree : aEvents = bEvents := Crypto.Kzg.FrMul.ARM64.public_trace aReplay bReplay
    (product_public a.nonzero (a.bound.trans a.machineBound) a.index b.index same (aCall.trans bCall.symm)
      (aLink.trans bLink.symm))
  have aBody := replay_linked (routine := Code.multiply) aReplay
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  have bBody := replay_linked (routine := Code.multiply) bReplay
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted Crypto.Kzg.FrMul.ARM64.verified_code.2)
  have bodyA := (aCmp.append aArg).append aBody
  have bodyB := (bCmp.append bArg).append bBody
  obtain ⟨aLatch, _⟩ := latch_path aStep.returned (bodyA.keeps_code a.rootCode) aStep.returnLive
  obtain ⟨bLatch, _⟩ := latch_path bStep.returned (bodyB.keeps_code b.rootCode) bStep.returnLive
  have traceA := bodyA.append aLatch
  have traceB := bodyB.append bLatch
  have branchEq := compare_events a b same.1
  have argsEq := argument_events (aPc.trans bPc.symm) ((stack s).trans (same.1.trans (stack t).symm))
  have latchEq := latch_events (aStep.returned.trans bStep.returned.symm)
    (aStep.returnStack.trans (same.1.trans bStep.returnStack.symm))
  rw [← branchEq, ← argsEq, ← agree, ← latchEq] at traceB
  have bodyCount := aReplay.event_count.trans Crypto.Kzg.FrMul.ARM64.verified_code.1
  refine ⟨_, ?_, traceA, traceB⟩
  simp only [List.length_append, decodedEvents_length, productCallTrace, List.length_singleton, bodyCount]
  rfl

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
