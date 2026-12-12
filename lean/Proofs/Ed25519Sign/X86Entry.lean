import Proofs.Ed25519Sign.X86Dispatch
import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg.X86_64 (local_memory_effect)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event pushedMemory)
open Crypto.Poly1305.X86_64 (CodeAuthority enteredCaller callerStack caller_enter_execution entered_caller_state)
open Crypto.SHA512Block.X86_64 (seedDecode MachineSeedReplay blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_granted fragmentPlacement_fromText)

theorem Replay.ofSeed {scope decoder bytes base authority before after code events}
    (path : MachineSeedReplay decoder bytes base authority before code events after)
    (rights : ScopedAuthority scope authority)
    (owned : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j)) :
    Replay scope before events after := by
  induction path with
  | nil => exact .nil _
  | @step s out i tail events data live fetch form observed grants _ ih =>
    exact .step ⟨decoder, bytes, base, owned, fetch⟩ live
      ⟨form.platform _ live, fun m same => local_memory_effect _ _ m _ form live observed same⟩
      (authorized_event (event := (s.rip, i, data)) rights (fun p h => (grants.1 p h).2)
        (fun a seen p h => (grants.2 a seen p h).2)) ih

theorem seed_events {decoder bytes base authority before after code events}
    (path : MachineSeedReplay decoder bytes base authority before code events after) :
    events = blockObservation code before := by
  induction path with
  | nil => rfl
  | step live fetch form observed grants tail ih => simp [blockObservation, observed, ih]

def entered (s : Cpu) := enteredCaller s 488#64 7

theorem entered_shape (s : Cpu) :
    (entered s).ms = s.ms ∧ (entered s).rip = s.rip + 17#64 ∧
      (entered s).regs = s.regs.set .rsp (s.regs.get .rsp - 536#64) ∧
      (entered s).mem = pushedMemory s 6 := by
  have stack : callerStack s 488#64 = s.regs.get .rsp - 536#64 := by
    rw [callerStack, BitVec.sub_sub]
    rfl
  simpa only [entered, stack] using entered_caller_state s 488#64 7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem entry_replay {scope : BorrowScope} {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base) (live : s.ms = none) (text : loaded image base s)
    (code : CodeAuthority image base authority) (rights : ScopedAuthority scope authority)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (frame : ∀ j < 48, canonical (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j)) :
    ∃ events, Replay scope s events (entered s) ∧ events.length = 7 ∧ events = blockObservation save s := by
  have run : X86.run save s = entered s := caller_enter_execution s 488#64 7 live
  have grant := callerEnter_granted (auth := authority) 488#64 7 live (fun i hi p hit => by
    obtain ⟨j, hj, rfl⟩ := hit
    change j < 8 at hj
    have k : 48 - 8 * (i + 1) + j < 48 := by omega
    have offset : s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
        s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (48 - 8 * (i + 1) + j) := by
      have delta : 48#64 - BitVec.ofNat 64 (8 * (i + 1)) =
          BitVec.ofNat 64 (48 - 8 * (i + 1)) :=
        BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
      rw [BitVec.ofNat_add, ← delta]
      bv_omega
    rw [offset]
    exact frame _ k)
  have path := fragmentPlacement_fromText (decoder := seedDecode) (code := save) (off := 0)
    (by decide +kernel) (by simpa using pc) text code grant (run ▸ (entered_shape s).1.trans live)
  obtain ⟨events, replay⟩ := path.replay
  have count := replay.event_count
  have trace := seed_events replay
  rw [run] at replay
  exact ⟨events, Replay.ofSeed replay rights owned, count, trace⟩

#print axioms entry_replay

end Crypto.Ed25519.Sign.X86_64
