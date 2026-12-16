import Proofs.BlsG2Mul.ARMLoop
import Proofs.BlsG2Mul.ARMBoundaryTrace

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length writeWords_outside)
open Crypto.ARM64.Imported (caller_region_write caller_outside_delta)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsG2Add.ARM64 (keepPlatform aligned_sub)
open EthLib.Cryptography.Bls (G1)

variable {base : Word} (c : Invocation base)

theorem Invocation.frame_aligned : (c.cpu.sp-96#64) &&& 15#64 = 0#64 :=
  aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.aligned) (by decide)

theorem Invocation.saves (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [← saved_base]
  exact caller_region_write _ _ c.saved_valid (fun p hit => c.writeStack p (c.saved_inside p hit))
    _ _ (by change _ ≤ 96; omega)

theorem Invocation.capture_step :
    LinkedExecution base c.cpu (decodedEvents capture c.cpu) (captured c.cpu) ∧
    Active c (captured c.cpu) ∧ (captured c.cpu).pc = base+44#64 := by
  have path := capture_replay c.pc (c.code .wrapper) c.live c.aligned c.frame_aligned c.saves
  have cap := capture_effect c.cpu c.aligned c.frame_aligned c.saves
  have same (p : Word) (outside : ¬(scopeAt base c.cpu).exclusive p) :
      (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
    rw [cap.memory]
    have far := caller_outside_delta _ c.saved_valid p (fun hit => outside (.inr (c.saved_inside p hit)))
    rw [saved_base] at far
    exact writeWords_outside _ _ _ _ _ far
  exact ⟨path,⟨(current c).advance path same,cap.stack,cap.result,cap.point,cap.scalar,cap.live.trans c.live,
    fun p _ => by rw [cap.memory]⟩,by rw [cap.pc,c.pc]⟩

def first (s : State) := counterSet (InitSite.start.done (captured s))
def startEvents (s : State) :=
  (decodedEvents capture s ++ decodedEvents InitSite.start.code (captured s)) ++
    decodedEvents counterCode (InitSite.start.done (captured s))

structure Start (c : Invocation base) : Prop where
  path : LinkedExecution base c.cpu (startEvents c.cpu) (first c.cpu)
  platform : Platform c.cpu (first c.cpu)
  ready : LoopState c (first c.cpu) 256 G1.zero
  active : Active c (captured c.cpu)
  init : InitStep c .start (captured c.cpu)

attribute [local irreducible] InitSite.done

theorem start : Start c := by
  obtain ⟨head,a,pc⟩ := c.capture_step
  have z := a.initialize .start pc
  let s := InitSite.start.done (captured c.cpu)
  have tail := counter_replay (base := base) (s := s) z.pc (z.active.images .wrapper) z.active.live
  obtain ⟨next,stack,live,mem,idx,out,src,key⟩ := counter_effect s
  have frame := decoded_register_frame keepPlatform capture c.cpu (by decide +kernel)
  have path := (head.append z.run).append tail
  have ready : Active c (counterSet s) :=
    ⟨z.active.toCurrent.advance tail (fun p _ => by rw [mem]),stack.trans z.active.sp,out.trans z.active.res,
      src.trans z.active.src,key.trans z.active.key,live.trans z.active.live,
      fun p hit => by rw [mem]; exact z.active.slots p hit⟩
  refine ⟨path,(frame.trans z.platform).trans (decoded_register_frame keepPlatform counterCode s (by decide +kernel)),
    ⟨ready,?_,idx,?_⟩,a,z⟩
  · change (counterSet s).pc = base+176#64
    rw [next,show s.pc = base+172#64 from z.pc,BitVec.add_assoc]; rfl
  · change Holds (counterSet s).mem _ _
    rw [mem]
    exact z.value

theorem start_length (s : State) : (startEvents s).length = 44 := by
  simp only [startEvents,List.length_append,decodedEvents_length]
  rfl

theorem counter_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents counterCode s = decodedEvents counterCode t := by
  simp (config := {decide := true}) [decodedEvents,counterCode,Crypto.ARM64.Imported.instructionObservation,
    Crypto.ARM64.Imported.dataAccesses,Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.State.writeReg64,
    Arm64.State.writeReg,Arm64.State.advancePC,pc,sp]

theorem start_public (d : Invocation base) (same : Same c.cpu d.cpu)
    (l : Start c) (r : Start d) : startEvents c.cpu = startEvents d.cpu := by
  have head := capture_public (c.pc.trans d.pc.symm) same.stack c.aligned d.aligned
    c.frame_aligned d.frame_aligned c.saves d.saves
  have mid := InitSite.start.events_public (c.capture_step.2.2.trans d.capture_step.2.2.symm)
    (l.active.stack_eq r.active same) l.init.grants r.init.grants
  have tail := counter_public (l.init.pc.trans r.init.pc.symm) (l.init.active.stack_eq r.init.active same)
  unfold startEvents
  rw [head,mid,tail]

#print axioms start
#print axioms start_public
end Crypto.BlsG2Mul.ARM64
