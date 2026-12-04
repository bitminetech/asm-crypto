import Proofs.X25519.ARM64Linked

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

theorem LinkedReplay.ofCall {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    {i : Fin 24} (path : Replay (image base) s [callInstr i] events out) :
    LinkedReplay base s events out := by
  apply LinkedReplay.ofReplay path .ladder
  intro op hit
  have eq := List.mem_singleton.mp hit
  subst op
  exact .ordinary (.call _)

theorem InvokedWork.linked {base : BitVec 64} {i : Fin 24} {job : Work} {s out : Arm64.State}
    (run : InvokedWork base i job s out) : ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, _, prep, call, ⟨_, work⟩, _, _⟩ := run.lowered
  have prepPath := LinkedReplay.ofLocal prep .ladder (checkStraightLine_permitted (prepare_checked i))
  have workPath := LinkedReplay.ofLocal work (.field job) (allWorkLocal job)
  exact ⟨_, prepPath.append ((LinkedReplay.ofCall call).append workPath)⟩

theorem InvokedSwap.linked {base : BitVec 64} {i : Fin 24} {left right : Slot} {swap : Bool}
    {s out : Arm64.State} (run : InvokedSwap base i left right swap s out) :
    ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, _, _, prep, call, work⟩ := run.trace
  have prepPath := LinkedReplay.ofLocal prep .ladder (checkStraightLine_permitted (prepare_checked i))
  have workPath := LinkedReplay.ofLocal work .swap
    (checkStraightLine_permitted Crypto.X25519Cswap.ARM64.image_checked)
  exact ⟨_, prepPath.append ((LinkedReplay.ofCall call).append workPath)⟩

theorem SwapPairAt.linked {base : BitVec 64} {i j : Fin 24} {swap : Bool} {s out : Arm64.State}
    (run : SwapPairAt base i j swap s out) : ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, x, z⟩ := run.swaps
  obtain ⟨_, one⟩ := x.linked
  obtain ⟨_, two⟩ := z.linked
  exact ⟨_, one.append two⟩

theorem WorkCalls.linked {base : BitVec 64} {i n : Nat} {s out : Arm64.State}
    (run : WorkCalls base i n s out) (live : out.status = .Running) :
    ∃ events, LinkedReplay base s events out := by
  induction run with
  | nil => exact ⟨[], .nil _ live⟩
  | cons _ first _ ih =>
    obtain ⟨_, front⟩ := first.linked
    obtain ⟨_, back⟩ := ih live
    exact ⟨_, front.append back⟩

theorem RoundRun.linked {base : BitVec 64} {s out : Arm64.State} {scalar : Nat} {i : Fin 255}
    {previous : Bool} (run : RoundRun base s out scalar i previous) :
    ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, _, setup, choose⟩ := run.maskPath
  obtain ⟨_, _, swaps, ⟨_, remember⟩, work, ⟨_, latch⟩⟩ := run.calls
  obtain ⟨_, swapPath⟩ := swaps.linked
  obtain ⟨_, workPath⟩ := work.linked latch.running
  have setupPath := LinkedReplay.ofLocal setup .ladder (checkStraightLine_permitted mask_replay_bytes.1)
  have choosePath := LinkedReplay.ofReplay choose .ladder (by
    intro op hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact .indexed
    · exact .ordinary (.localStep (List.all_eq_true.mp
        (checkStraightLine_permitted mask_replay_bytes.2.2) op tail)))
  have rememberPath := LinkedReplay.ofLocal remember .ladder (by decide +kernel)
  have latchPath := LinkedReplay.ofLocal latch .ladder (checkStraightLine_permitted loop_control_bytes.2.1)
  exact ⟨_, setupPath.append (choosePath.append (swapPath.append
    (rememberPath.append (workPath.append latchPath))))⟩

theorem LoopRun.linked {base : BitVec 64} {s out : Arm64.State} {scalar n : Nat}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out) :
    ∃ events, LinkedReplay base s events out := by
  induction run with
  | last round => exact round.linked
  | more _ round _ ih =>
    obtain ⟨_, first⟩ := round.linked
    obtain ⟨_, remaining⟩ := ih
    exact ⟨_, first.append remaining⟩

theorem InvokedInverse.linked {base : BitVec 64} {s out : Arm64.State}
    (run : InvokedInverse base s out) : ∃ events, LinkedReplay base s events out := by
  obtain ⟨_, _, prep, call, body⟩ := run.path
  have prepPath := LinkedReplay.ofLocal prep .ladder (checkStraightLine_permitted (prepare_checked invertSite))
  exact ⟨_, prepPath.append ((LinkedReplay.ofCall call).append (LinkedReplay.ofInverse body))⟩

end Crypto.X25519.Ladder.ARM64
