import Proofs.BlsSkToPk.ARMParser

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def decided (base : Address) (s : State) := runDecoded gate (parsedState base s)
def destination (base : Address) (ok : Bool) := base + if ok then 56#64 else 184#64
def decisionTrace (base : Address) (s : State) :=
  parseTrace base s ++ [⟨base+52#64,destination base (accepted (key s)),(layoutAt s).low,(layoutAt s).low,[]⟩]

theorem gate_segment {base sp : Address} {u : State} (ok : Bool)
    (pc : u.pc = base + 52#64) (stack : u.sp = sp) (live : u.status = .Running)
    (result : u.readReg64 .x0 = if ok then 0#64 else 4#64)
    (code : (wrapper base).CodeLoaded u.mem) :
    LinkedExecution (imageAt base) u [⟨base+52#64,destination base ok,sp,sp,[]⟩] (runDecoded gate u) ∧
    runDecoded gate u = u.setPC (destination base ok) := by
  have next : runDecoded gate u = u.setPC (destination base ok) := by
    rw [branch,pc,result]
    cases ok <;> simp [destination,BitVec.add_assoc]
  have step := segment fragments.2.2.1 pc code (by rw [next]; exact live)
  have trace : decodedEvents gate u = [⟨base+52#64,destination base ok,sp,sp,[]⟩] := by
    have one : decodedEvents gate u =
        [⟨u.pc,(runDecoded gate u).pc,u.sp,(runDecoded gate u).sp,[]⟩] := by rw [gate_bytes]; rfl
    rw [one,next]
    simp only [State.setPC,pc,stack]
  rw [trace] at step
  exact ⟨step,next⟩

theorem gate_path {base : Address} {s : State} (r : Resources base s) :
    LinkedExecution (imageAt base) s (decisionTrace base s) (decided base s) ∧
    decided base s = (parsedState base s).setPC (destination base (accepted (key s))) := by
  obtain ⟨run,h⟩ := parse_path r
  obtain ⟨step,next⟩ := gate_segment (accepted (key s)) h.pc h.stack h.live
    (h.result.trans (accepted_status _)) (run.keeps_code r.loaded)
  exact ⟨run.append step,next⟩

end Crypto.BlsSkToPk.ARM64
