import Proofs.Ed25519Verify.X86KeyGate
import Proofs.Ed25519Verify.X86DecodeCall

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.Sign.X86_64 (Replay seed_events)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)
open private key_test from Proofs.Ed25519Verify.X86KeyGate

def keyFront := [keyTest, acceptedJump]
def keyReject := [rejectStatus, rejectJump]

def keyTrace (base : Val) (accepted : Bool) : List Event :=
  [(base + 41#64, keyTest, []), (base + 44#64, acceptedJump, [])] ++
    if accepted then [] else [(base + 46#64, rejectStatus, []), (base + 51#64, rejectJump, [])]

theorem key_checked : checkedFragment decode image 41 keyFront = true ∧
    checkedFragment decode image 46 keyReject = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem key_replay {base scope s auth}
    (pc : s.rip = base + 41#64) (live : s.ms = none)
    (text : loaded image base s) (code : CodeAuthority image base auth)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (unwritten : ∀ j < byteLength image, ¬scope.exclusive (base + BitVec.ofNat 64 j))
    (accepted : canonical (s.rip + 15#64) = true)
    (rejected : canonical (s.rip + 476#64) = true) :
    Replay scope s (keyTrace base (decide (s.regs.get .rax = 0#64))) (keyGate s) := by
  let testState := step keyTest s
  have test := key_test s live
  have jumpTarget : testState.rip + 2#64 + 10#64 = s.rip + 15#64 := by
    rw [show testState.rip = _ from test.1, BitVec.add_assoc, BitVec.add_assoc]; rfl
  let middle := step acceptedJump testState
  have branched : middle =
      {testState with rip := if s.regs.get .rax = 0#64 then s.rip + 15#64 else s.rip + 5#64} := by
    unfold middle
    rw [show step acceptedJump testState = _ from step_jcc (s := testState) (len := 2) .e 10
      test.2.2.2.1 (fun _ => jumpTarget.symm ▸ accepted)]
    change { testState with rip := if Cc.e.eval testState.flags then testState.rip + 2#64 + 10#64
      else testState.rip + 2#64 } = _
    rw [show Cc.e.eval testState.flags = decide (s.regs.get .rax = 0#64) from test.2.2.2.2,
      jumpTarget, show testState.rip = _ from test.1, BitVec.add_assoc]
    simp
  have midLive : middle.ms = none := by rw [branched]; exact test.2.2.2.1
  have grants : observedDataGrants auth keyFront s := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have front := fragmentPlacement_fromText key_checked.1 pc text code grants midLive
  obtain ⟨seen, ran⟩ := front.replay
  have frontEvents : seen = [(base+41#64,keyTest,[]),(base+44#64,acceptedJump,[])] := by
    rw [seed_events ran]
    change [(s.rip,keyTest,[]),(testState.rip,acceptedJump,[])] = _
    rw [pc, show testState.rip = _ from test.1, pc, BitVec.add_assoc]
    rfl
  have first : Replay scope s [(base+41#64,keyTest,[]),(base+44#64,acceptedJump,[])] middle :=
    frontEvents ▸ (Replay.ofSeed ran rights owned)
  by_cases ok : s.regs.get .rax = 0#64
  · simpa [keyGate, keyTrace, ok, middle, testState] using first
  · have midPC : middle.rip = base + 46#64 := by
      rw [branched, if_neg ok, pc, BitVec.add_assoc]; rfl
    have textNext : loaded image base middle := by
      intro j fit
      exact (congrArg UInt8.ofBitVec (first.frame _ (unwritten _ fit))).trans (text j fit)
    have later : (run keyReject middle).ms = none := by
      have result := (key_gate s live accepted rejected).2.2.2
      simpa only [keyGate, if_neg ok] using result
    have grantsNext : observedDataGrants auth keyReject middle := by
      exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    have last := fragmentPlacement_fromText key_checked.2 midPC textNext code grantsNext later
    obtain ⟨evs, tail⟩ := last.replay
    have restEvents : evs = [(base+46#64,rejectStatus,[]),(base+51#64,rejectJump,[])] := by
      rw [seed_events tail]
      change [(middle.rip,rejectStatus,[]),((step rejectStatus middle).rip,rejectJump,[])] = _
      rw [show step rejectStatus middle = _ from Crypto.Kzg.Challenge.X86_64.move_imm_d middle .rax 5 5 midLive]
      simp only [midPC, BitVec.add_assoc]
      rfl
    have second : Replay scope middle [(base+46#64,rejectStatus,[]),(base+51#64,rejectJump,[])]
        (run keyReject middle) := restEvents ▸ Replay.ofSeed tail rights owned
    simpa [keyGate, keyTrace, ok, keyReject, middle, testState, run] using first.append second

#print axioms key_replay

end Crypto.Ed25519.Verify.X86_64
