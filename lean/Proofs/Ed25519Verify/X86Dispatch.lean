import Proofs.Ed25519Verify.X86Stages

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (ReportedAccess Event)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (fetch_loaded loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText observedDataGrants)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)
open private call_effects from Proofs.Ed25519Sign.X86Dispatch

private theorem Stage.grants (stage : Stage) (s : Cpu) (auth : Authority) :
    observedDataGrants auth stage.setup s := by
  cases stage <;> simp only [Stage.setup, observedDataGrants]
  all_goals repeat' first | exact ⟨[], rfl, by simp⟩ | constructor

def publicTrace (pc : Val) (code : List Instr) : List Event :=
  Crypto.Ed25519.Sign.X86_64.setupTrace pc code

open private mov based adr mov_effect lea_based lea_relative from Proofs.Ed25519Sign.X86Stages

private inductive EmptySetup : List Instr → Prop where
  | nil : EmptySetup []
  | for_mov (d r : GPR) {tail : List Instr} (rest : EmptySetup tail) :
      EmptySetup (mov d r :: tail)
  | for_based (d r : GPR) (v : Val) (n : Nat) {tail : List Instr} (rest : EmptySetup tail) :
      EmptySetup (based d r v n :: tail)
  | for_adr (d : GPR) (v : Val) {tail : List Instr} (rest : EmptySetup tail) :
      EmptySetup (adr d v :: tail)

private theorem EmptySetup.observed {code : List Instr} (path : EmptySetup code) (s : Cpu)
    (live : s.ms = none) :
    Crypto.SHA512Block.X86_64.blockObservation code s = publicTrace s.rip code := by
  induction path generalizing s with
  | nil => rfl
  | for_mov d r rest ih =>
    have next : (step (mov d r) s).ms = none := by rw [mov_effect s d r live]; exact live
    rw [Crypto.SHA512Block.X86_64.blockObservation, ih _ next, mov_effect s d r live]
    rfl
  | for_based d r v n rest ih =>
    have next : (step (based d r v n) s).ms = none := by rw [lea_based s d r v n live]; exact live
    rw [Crypto.SHA512Block.X86_64.blockObservation, ih _ next, lea_based s d r v n live]
    rfl
  | for_adr d v rest ih =>
    have next : (step (adr d v) s).ms = none := by rw [lea_relative s d v live]; exact live
    rw [Crypto.SHA512Block.X86_64.blockObservation, ih _ next, lea_relative s d v live]
    rfl

private theorem ready_observation (stage : Stage) (s : Cpu) (live : s.ms = none) :
    Crypto.SHA512Block.X86_64.blockObservation stage.setup s = publicTrace s.rip stage.setup := by
  apply EmptySetup.observed _ s live
  cases stage <;>
    repeat' first | exact EmptySetup.nil | apply EmptySetup.for_mov | apply EmptySetup.for_based | apply EmptySetup.for_adr

def Stage.trace (stage : Stage) (base sp : Val) : List Event :=
  publicTrace (base + BitVec.ofNat 64 stage.start) stage.setup ++
    [(base + BitVec.ofNat 64 stage.site, stage.call, [⟨true, sp - 8#64, 8⟩])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem Stage.dispatch {scope : BorrowScope} {base : Val} {s : Cpu} {auth : Authority} (stage : Stage)
    (pc : s.rip = base + BitVec.ofNat 64 stage.start) (live : s.ms = none)
    (text : loaded image base s) (code : CodeAuthority image base auth) (rights : ScopedAuthority scope auth)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (slot : ∀ j < 8, scope.exclusive (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j))
    (target : canonical (stage.address base) = true) :
    Replay scope s (stage.trace base (s.regs.get .rsp)) (stage.entry s) := by
  let before := stage.ready s
  have ready := stage.ready_effect base s pc live
  have runShape : run stage.setup s = before := rfl
  have path := fragmentPlacement_fromText stage.decode.1 pc text code (stage.grants s auth)
    (runShape.symm ▸ ready.live)
  obtain ⟨events, replay⟩ := path.replay
  have shape := Crypto.Ed25519.Sign.X86_64.seed_events replay
  rw [runShape] at replay
  have stillText : loaded image base before := by
    unfold loaded
    rw [show before.mem = _ from ready.memory]
    exact text
  have destination : before.rip + 5#64 + stage.delta = stage.address base := by
    rw [show before.rip = _ from ready.rip, Stage.delta, Stage.address, BitVec.ofNat_add]
    bv_omega
  have fits : stage.site < 2^64 := by cases stage <;> decide +kernel
  have extent : stage.site + 5 ≤ byteLength image := by cases stage <;> decide +kernel
  have fetched := fetch_loaded stillText ready.rip fits stage.decode.2
  have access : CallAccess scope (ReportedAccess before.rip stage.call (seedCallAccess before)) := by
    refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
    · rintro p (⟨j, small, rfl⟩ | ⟨a, seen, read, _⟩)
      · rw [show before.rip = _ from ready.rip, BitVec.add_assoc, ← BitVec.ofNat_add]
        change j < 5 at small
        exact owned _ (by omega)
      · rw [seedCallAccess, List.mem_singleton] at seen
        subst a
        cases read
    · rintro p ⟨a, seen, _, j, small, rfl⟩
      rw [seedCallAccess, List.mem_singleton] at seen
      subst a
      change scope.exclusive (before.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
      rw [show before.regs.get .rsp = _ from ready.sp]
      exact slot j small
  have call : Replay scope before [(before.rip, stage.call, seedCallAccess before)] (stage.entry s) :=
    .step ⟨Crypto.Ed25519.Verify.X86_64.decode, image, base, owned, fetched⟩ ready.live
      (call_effects _ _ ready.live (destination.symm ▸ target)) access (.nil _)
  rw [Stage.trace, ← pc, ← ready_observation stage s live, ← shape, ← ready.rip]
  have sp : before.regs.get .rsp = s.regs.get .rsp := ready.sp
  rw [← sp]
  exact (Replay.ofSeed replay rights owned).append call

end Crypto.Ed25519.Verify.X86_64
