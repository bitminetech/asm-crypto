import Proofs.BlsAggregateKeys.ARMMoveTrace

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (pointValue coordinates)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey BlsError)

set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

structure Committing (s : State) (p : G1 Fp) (t : State) : Prop where
  active : Active s t
  pc : t.pc = s.pc + 212#64
  output : t.readReg64 .x20 = (output s).base
  value : pointValue t.mem (layoutAt s).low = coordinates p

def done (s : State) (result : Sum) (t : State) : Prop :=
  match result with
  | .ok p => Committing s p t
  | .error .emptyPubkeyList => Returning s 9#64 t
  | .error _ => Returning s 5#64 t

def model (s : State) : LoopModel State InstructionObservation where
  path := LinkedExecution (imageAt s.pc)
  append := fun h k => h.append k
  ready := Ready s
  done := done s
  nil := by
    intro t p h
    change Committing s p t at h
    exact .nil _ h.active.live

theorem iterate_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (count : s.readReg64 .x22 = t.readReg64 .x22) :
    decodedEvents iterate s = decodedEvents iterate t ∧ (decodedEvents iterate s).length = 3 := by
  obtain ⟨_,_,_,_,a,b,_,c⟩ := advance_effect s
  obtain ⟨_,_,_,_,d,e,_,f⟩ := advance_effect t
  have prefixEq : decodedEvents advance s = decodedEvents advance t := by
    simp [advance,Crypto.Poly1305.ARM64.addImm,decodedEvents,instructionObservation,dataAccesses,
      Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.writeReg,State.writeReg64,
      State.setPState,State.advancePC,pc,sp]
  rw [iterate_bytes,decodedEvents_append,decodedEvents_append,back_event,back_event,a,b,c,d,e,f,
    prefixEq,pc,sp,count]
  exact ⟨rfl,rfl⟩

variable {s t : State} {i : Nat} {k : BLSPubkey} {p : G1 Fp} {tail : Keys}

theorem Moved.next (r : Moved s i p t) (v : Placed s)
    (c : Header.Cursor (header s) s.mem i k tail) (code : (wrapper s.pc).CodeLoaded s.mem) :
    LinkedExecution (imageAt s.pc) t (decodedEvents iterate t) (runDecoded iterate t) ∧
      (model s).atIndex (i+1) tail p (runDecoded iterate t) := by
  obtain ⟨ptr,cnt,out,mem,sp,live,pc⟩ := iterate_effect t
  obtain ⟨_,before⟩ := r.active.path
  have run := segment fragments.2.2.2.2.2.2.2.2.1 r.pc
    (before.keeps_code code) (live.trans r.active.live)
  have next := r.active.next run sp (live.trans r.active.live) mem
  have key := ptr.trans ((congrArg (· + 48#64) r.regs.key).trans ((header s).slot_succ i).symm)
  have count : t.readReg64 .x22 - 1#64 = (header s).remaining (i+1) :=
    (congrArg (· - 1#64) r.regs.count).trans ((header s).remaining_succ c.inside)
  have value := (congrArg (fun m => pointValue m (layoutAt s).low) mem).trans r.value
  rw [r.pc,count] at pc
  simp only [c.finished v.input] at pc
  refine ⟨run,?_⟩
  cases tail with
  | nil =>
    refine ⟨next,?_,out.trans r.regs.output,value⟩
    rw [pc,if_pos rfl,BitVec.add_assoc];rfl
  | cons j ks =>
    refine ⟨next,?_,⟨out.trans r.regs.output,key,cnt.trans count⟩,c.next.suffix,value⟩
    rw [pc,if_neg (by simp),BitVec.add_assoc];rfl

def closeTrace (t : State) := moveTrace t ++ decodedEvents iterate (moved t)
def advanced (t : State) := runDecoded iterate (moved t)

theorem Added.close (r : Added s i p t) (v : Placed s) (a : AdditionImage (addBase s.pc) s)
    (c : Header.Cursor (header s) s.mem i k tail) (code : (wrapper s.pc).CodeLoaded s.mem) :
    LinkedExecution (imageAt s.pc) t (closeTrace t) (advanced t) ∧
    (model s).atIndex (i+1) tail p (advanced t) ∧ Moved s i p (moved t) ∧ Copying (moving t) := by
  obtain ⟨run,mid,copy⟩ := r.move v a code
  obtain ⟨step,final⟩ := mid.next v c code
  exact ⟨run.append step,final,mid,copy⟩

theorem close_public {b x : State} (same : Public s b)
    (l : Added s i p t) (r : Added b i p x)
    (u : Moved s i p (moved t)) (y : Moved b i p (moved x))
    (a : Copying (moving t)) (d : Copying (moving x)) :
    closeTrace t = closeTrace x ∧ (closeTrace t).length = 42 := by
  obtain ⟨move,m⟩ := move_public _ _ a d (by rw [l.pc,r.pc,same.pc])
    (by rw [l.active.stack,r.active.stack,same.stack])
  obtain ⟨next,n⟩ := iterate_public (moved t) (moved x) (by rw [u.pc,y.pc,same.pc])
    (by rw [u.active.stack,y.active.stack,same.stack]) (by rw [u.regs.count,y.regs.count,same.layout])
  unfold closeTrace
  rw [List.length_append,m,n,move,next]
  exact ⟨rfl,rfl⟩

end Crypto.BlsAggregateKeys.ARM64
