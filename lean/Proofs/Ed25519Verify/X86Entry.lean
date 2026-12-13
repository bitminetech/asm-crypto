import Proofs.Ed25519Verify.X86Code
import Proofs.Ed25519Sign.X86Entry

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (decodeAt loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority callerEnter enteredCaller callerStack caller_enter_execution)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.Sign.X86_64 (Replay seed_events)
open Crypto.Ed25519.PublicKey.X86_64 (callerEnter_granted fragmentPlacement_fromText)

def entered (s : Cpu) := enteredCaller s 616#64 7

def save : List Instr := callerEnter 616#64 7

theorem entered_shape (s : Cpu) :
    (entered s).ms = s.ms ∧ (entered s).rip = s.rip + 17#64 ∧
      (entered s).regs = s.regs.set .rsp (s.regs.get .rsp - 664#64) ∧
      (entered s).mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6 := by
  have stack : callerStack s 616#64 = s.regs.get .rsp - 664#64 := by
    rw [callerStack, BitVec.sub_sub]
    rfl
  simpa only [entered, stack] using
    Crypto.Poly1305.X86_64.entered_caller_state s 616#64 7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem entry_replay {scope : BorrowScope} {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base) (live : s.ms = none) (text : loaded image base s)
    (code : CodeAuthority image base authority) (rights : ScopedAuthority scope authority)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (frame : ∀ j < 48, canonical (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j)) :
    ∃ events, Replay scope s events (entered s) ∧ events.length = 7 ∧
      events = blockObservation save s := by
  have run : X86.run save s = entered s := caller_enter_execution s 616#64 7 live
  have grant := callerEnter_granted (auth := authority) 616#64 7 live (fun i hi p hit => by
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
  have path := fragmentPlacement_fromText (decoder := decode) (code := save) (off := 0)
    (by decide +kernel) (by simpa using pc) text code grant (run ▸ (entered_shape s).1.trans live)
  obtain ⟨events, replay⟩ := path.replay
  have count := replay.event_count
  have trace := seed_events replay
  rw [run] at replay
  exact ⟨events, Replay.ofSeed replay rights owned, count, trace⟩

end Crypto.Ed25519.Verify.X86_64
