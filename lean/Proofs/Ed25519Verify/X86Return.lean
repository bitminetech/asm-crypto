import Proofs.Ed25519Verify.X86Entry
import Proofs.Ed25519Expand.X86SuffixAdmission

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.Sign.X86_64 (Replay seed_events)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText observedDataGrants popAccesses)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority returnCode returnSlots releaseFrame release_step return_run
  restored_live restoredState)

def restore := returnCode 616#64 7

def returned (s : Cpu) := restoredState s 616#64 7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem return_replay {scope : BorrowScope} {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 517#64) (live : s.ms = none)
    (text : loaded image base s) (code : CodeAuthority image base authority)
    (rights : ScopedAuthority scope authority)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + 616#64 + 48#64)) = true)
    (stack : ∀ j < 56, canonical (s.regs.get .rsp + 616#64 + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rsp + 616#64 + BitVec.ofNat 64 j)) :
    ∃ events, Replay scope s events (returned s) ∧ events.length = 8 ∧ events = blockObservation restore s := by
  have granted : observedDataGrants authority restore s := by
    change observedDataGrants authority (returnCode 616#64 7) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s 616#64 7 live]
    apply popAccesses (s := releaseFrame s 616#64 7) returnSlots live
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s 616#64 7).regs.get .rsp = s.regs.get .rsp + 616#64 := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact stack j fit
  have done : X86.run restore s = returned s := return_run s 616#64 7 live link
  have running : (X86.run restore s).ms = none :=
    (congrArg Cpu.ms done).trans ((restored_live s 616#64 7).trans live)
  have placed := fragmentPlacement_fromText (decoder := decode) (code := restore) (off := 517)
    (by decide +kernel) pc text code granted running
  obtain ⟨events, replay⟩ := placed.replay
  have count := replay.event_count
  have observed := seed_events replay
  rw [done] at replay
  exact ⟨events, Replay.ofSeed replay rights owned, count, observed⟩


end Crypto.Ed25519.Verify.X86_64
