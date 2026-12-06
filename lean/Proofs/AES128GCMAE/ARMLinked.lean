import Proofs.AES128GCMAE.ARMCalls
import Proofs.ARM64.LinkedExecution

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation loaded_fetch_of_fetch address_delta)
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrNativeRun)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay call_state)

inductive Image
  | wrapper
  | aes (r : CtrRoutine)
  | hash

def imageAt (base : BitVec 64) : Image → Program
  | .wrapper => routineImage instructions base
  | .aes r => r.program (aesBase base)
  | .hash => AES128GHASH.ARM64.image (hashBase base)

theorem CodeLoaded.kept {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (images : CodeLoaded base s.mem) (run : LinkedExecution (imageAt base) s events t) : CodeLoaded base t.mem :=
  ⟨run.keeps_code images.wrapper, fun r => run.keeps_code (images.aes r),
    run.keeps_code images.literals, run.keeps_code images.hash⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem aes_path {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : CtrNativeRun (aesBase base) s events t) : LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil _ active => exact .nil _ active
  | @step before after op routine events allowed active site loaded _ ih =>
    have permission : Operation op := by
      cases allowed with
      | localStep checked => exact .localStep checked
      | call displacement => exact .call displacement
    exact LinkedExecution.step (imageAt := imageAt base) (routine := .aes routine) permission active site loaded ih

theorem wrapper_fragment {base : BitVec 64} {s : State} {off : Nat} {ops : List Instr}
    (checked : checkStraightLine (routineImage instructions) off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : CodeLoaded base s.mem)
    (live : (runDecoded ops s).status = .Running) :
    ∃ events, Replay (imageAt base .wrapper) s ops events (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s events (runDecoded ops s) := by
  obtain ⟨events, path⟩ := fragment_replay checked pc loaded.wrapper live
  exact ⟨events, path, replay_linked (imageAt := imageAt base) (routine := .wrapper) path (checkStraightLine_permitted checked)⟩

theorem CallSite.target_state (site : CallSite) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    let called := execute site.operation s
    called.pc = base + BitVec.ofNat 64 site.target ∧ called.readReg64 .lr = s.pc + 4#64 ∧
      called.mem = s.mem ∧ called.sp = s.sp ∧ called.status = s.status := by
  rw [CallSite.operation, call_state]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  change s.pc + BitVec.ofNat 64 (site.target - site.offset) = _
  rw [pc]
  exact site.address base

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem CallSite.native (site : CallSite) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (loaded : CodeLoaded base s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation site.operation s] (execute site.operation s) := by
  have fits : site.offset < 2 ^ 64 := by cases site <;> decide +kernel
  have offset : (s.pc - base).toNat = site.offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch s.pc = some site.operation := by
    change (((routineImage instructions) base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact site.decoded
  have image : (imageAt base .wrapper).CodeLoaded s.mem := loaded.wrapper
  have fetched : (imageAt base .wrapper).fetchMem s.mem s.pc = some site.operation := loaded_fetch_of_fetch image declared
  have continued : LinkedExecution (imageAt base) (execute site.operation s) [] (execute site.operation s) :=
    .nil _ ((site.target_state pc).2.2.2.2.trans live)
  exact LinkedExecution.step (imageAt := imageAt base) (routine := .wrapper) (.call _) live declared fetched continued

end Crypto.AES128GCMAE.ARM64
