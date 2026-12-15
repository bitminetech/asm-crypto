import Proofs.BlsEthAggregatePubkeys.ARMChild

namespace Crypto.BlsEthAggregatePubkeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def destination (base code : Address) := base + if code = 0#64 then 48#64 else 64#64

theorem gate_segment {base sp : Address} {u : State} (val : Address)
    (pc : u.pc = base + 44#64) (stack : u.sp = sp) (live : u.status = .Running)
    (result : u.readReg64 .x0 = val)
    (code : (wrapper base).CodeLoaded u.mem) :
    LinkedExecution (imageAt base) u [⟨base+44#64,destination base val,sp,sp,[]⟩] (runDecoded gate u) ∧
    runDecoded gate u = u.setPC (destination base val) := by
  have next : runDecoded gate u = u.setPC (destination base val) := by
    rw [branch,pc,result]
    unfold destination;split <;> rw [BitVec.add_assoc] <;> rfl
  have step := segment fragments.2.2.1 pc code (by rw [next]; exact live)
  have trace : decodedEvents gate u = [⟨base+44#64,destination base val,sp,sp,[]⟩] := by
    have one : decodedEvents gate u =
        [⟨u.pc,(runDecoded gate u).pc,u.sp,(runDecoded gate u).sp,[]⟩] := by rw [gate_bytes]; rfl
    rw [one,next]
    simp only [State.setPC,pc,stack]
  rw [trace] at step
  exact ⟨step,next⟩

variable {base : Address} {s t : State}

theorem rejected (r : Resources base s) (h : Aggregated base s t)
    (bad : status (list s) ≠ 0#64)
    (code : (wrapper base).CodeLoaded t.mem) :
    LinkedExecution (imageAt base) t
      [⟨base+44#64,base+64#64,(layoutAt s).low,(layoutAt s).low,[]⟩] (runDecoded gate t) ∧
      Exit base s (runDecoded gate t) := by
  obtain ⟨step,next⟩ := gate_segment _ h.pc h.stack h.live h.code code
  rw [destination,if_neg bad] at step next
  rw [next] at step ⊢
  refine ⟨step,rfl,h.stack,h.live,h.code,⟨?_,?_,?_⟩,h.saved⟩
  · intro bytes ok
    exact (bad (by rw [status,ok];rfl)).elim
  · exact fun _ p hit => h.frame p (fun x => r.outputSeparate p hit (.inr x))
  · exact fun p hit _ => h.frame p hit

end Crypto.BlsEthAggregatePubkeys.ARM64
