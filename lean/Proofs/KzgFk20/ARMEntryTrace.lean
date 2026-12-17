import Proofs.KzgFk20.ARMReserve
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length enteredState)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals)
open Crypto.X25519.Mul.ARM64 (mov)

open Crypto.HMACSHA256.ARM64 (enter_code save_code_events)

theorem args_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents pointers s = decodedEvents pointers t := by
  simp (config := {decide := true}) [decodedEvents,pointers,setupOps,instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc,pc,sp]


theorem entry_public (h : w.Initial b s) (g : w.Initial b' t) :
    entryEvents s = entryEvents t ∧ (entryEvents s).length ≤ 28 := by
  have pc := h.site.trans g.site.symm
  have sp : s.sp = t.sp := congrArg Stack.top (h.frame.symm.trans g.frame)
  unfold entryEvents
  constructor
  · have enter : decodedEvents (Crypto.HMACSHA256.ARM64.saveCode 96#64) s =
        decodedEvents (Crypto.HMACSHA256.ARM64.saveCode 96#64) t := by
      rw [save_code_events _ _ h.stackAligned h.frameAligned h.saveWrite,
        save_code_events _ _ g.stackAligned g.frameAligned g.saveWrite]
      simp [pc,sp]
    rw [capture_bytes,decodedEvents_append,decodedEvents_append,enter,
      enter_code _ _ h.stackAligned h.frameAligned h.saveWrite,
      enter_code _ _ g.stackAligned g.frameAligned g.saveWrite]
    apply congrArg (decodedEvents (Crypto.HMACSHA256.ARM64.saveCode 96#64) t ++ ·)
    apply args_public <;> simp [reserveLocals,enteredState,pc,sp]
  · rw [decodedEvents_length];decide +kernel

#print axioms entry_public

end Session

end Crypto.Kzg.Fk20.ARM64
