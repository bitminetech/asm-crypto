import Proofs.Secp256k1Sign.ARMCallCode

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

structure Entered (os : SignImage.ARM64.System) (i : Fin 16) (base : BitVec 64) (s t : State) : Prop where
  target : t.pc = base + destination os (armX86Operation i)
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (site i) + 4#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  saved : ∀ r : BitVec 5, r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def enter (os) (i : Fin 16) (s : State) := runDecoded [transfer os i] s

theorem transfer_effect (os) (i : Fin 16) {s : State} {base : BitVec 64}
    (pc : s.pc = base + BitVec.ofNat 64 (site i)) :
    Entered os i base s (enter os i s) := by
  refine ⟨?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try intro r h
  all_goals simp (config := {decide := true}) [enter,transfer,runDecoded,execInstWithSvc,
    State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write, *]
  all_goals bv_omega

theorem transfer_public (os) (i : Fin 16) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents [transfer os i] s = decodedEvents [transfer os i] t := by
  simp [transfer,decodedEvents,instructionObservation,dataAccesses,pc,sp,
    execInstWithSvc,State.writeReg64,State.setPC]

theorem transfer_replay (os) (i : Fin 16) {s : State} {base : BitVec 64}
    (pc : s.pc = base + BitVec.ofNat 64 (site i)) (live : s.status = .Running)
    (code : (program os base ()).CodeLoaded s.mem) :
    LinkedExecution (program os base) s (decodedEvents [transfer os i] s) (enter os i s) := by
  obtain ⟨checked,fit⟩ := transfer_checked os i
  have fetched : (program os base ()).fetch s.pc = some (transfer os i) := by
    have rel : (s.pc - base).toNat = site i := by
      rw [pc,Crypto.ARM64.Imported.address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    change (((program os base ()).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [rel]
    exact checked
  exact .step (routine := ()) (.call _) live fetched
    (Crypto.ARM64.Imported.loaded_fetch_of_fetch code fetched) (.nil _ live)

end Crypto.Secp256k1.Sign.ARM64
