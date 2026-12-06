import Proofs.Ed25519ScalarReduce.ARMInvocation
import Proofs.ARM64.LinkedExecution
import Proofs.Ed25519PublicKey.ARM64LinkedBranch

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_replays)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)

abbrev LinkedRun (base : Addr) := LinkedExecution (Text.program base)

theorem replay_entry_fragment {base : Addr} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine program off code = true)
    (cursor : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    ∃ events, LinkedRun base s events (runDecoded code s) := by
  obtain ⟨events, replay⟩ :=
    fragment_replay (bytes := ScalarReduceImage.ARM64.instructions) checked cursor loaded live
  exact ⟨events, Crypto.ARM64.Linked.replay_linked (routine := Text.entry) replay
    (checkStraightLine_permitted checked)⟩

theorem replay_entry_call {base : Addr} {s : Arm64.State} {off : Nat} {delta : Addr}
    (cursor : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt program off = some (.bl delta))
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedRun base s [instructionObservation (.bl delta) s] (linkedBranch s delta) := by
  have path :=
    linkedBranch_replays ScalarReduceImage.ARM64.instructions base s off delta fits decoded cursor loaded live
  cases path with
  | step running site fetch rest =>
      cases rest with
      | nil _ final =>
          exact LinkedExecution.step (routine := Text.entry) (.call delta) running site fetch (.nil _ final)

end Crypto.Ed25519.ScalarReduce.ARM64
