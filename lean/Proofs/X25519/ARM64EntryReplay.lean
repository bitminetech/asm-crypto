import Proofs.X25519.ARM64Prologue

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)

structure EntryReplay (base : BitVec 64) (s : Arm64.State) : Prop where
  before : ∃ trace, Replay (image base) s saveFrame trace (prologue s)
  scalar : ∃ trace, Replay (image base) (prologue s) loadScalar trace (scalarEntry (prologue s))
  coordinate : ∃ trace, Replay (image base) (scalarEntry (prologue s)) loadCoordinate trace
    (coordinateEntry (prologue s))
  points : ∃ trace, Replay (image base) (coordinateEntry (prologue s)) initializePoints trace
    (pointEntry (prologue s))
  final : ∀ p : Arm64.Program, p.CodeLoaded s.mem → p.CodeLoaded (pointEntry (prologue s)).mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem entry_replay {base : BitVec 64} {s : Arm64.State}
    (pc : s.pc = base) (running : s.status = .Running) (loaded : (image base).CodeLoaded s.mem)
    (pro : PrologueEffect s) (grants : EntryGrants (prologue s)) :
    EntryReplay base s := by
  let body := prologue s
  have atPrologue : s.pc = base + BitVec.ofNat 64 0 := by rw [pc]; exact (BitVec.add_zero base).symm
  have bodyLive : body.status = .Running := pro.live.trans running
  obtain ⟨first, save⟩ := fragment_replay entry_bytes.1 atPrologue loaded bodyLive
  have codeBody {p : Arm64.Program} (code : p.CodeLoaded s.mem) := replay_keeps_other_image save
    (checkStraightLine_permitted entry_bytes.1) code
  have onScalar : body.pc = base + 32 := pro.pc.trans (congrArg (· + 32) pc)
  have ss := scalar_copy body grants.aligned grants.scalarRead grants.scalarWrite
  have scalarLive : (scalarEntry body).status = .Running := ss.2.2.2.2.1.trans bodyLive
  obtain ⟨second, copyScalar⟩ := fragment_replay entry_bytes.2.1 onScalar (codeBody loaded) scalarLive
  have codeScalar {p : Arm64.Program} (code : p.CodeLoaded s.mem) := replay_keeps_other_image copyScalar
    (checkStraightLine_permitted entry_bytes.2.1) (codeBody code)
  have onCoordinate : (scalarEntry body).pc = base + 64 := by
    change (runDecoded loadScalar body).pc = _
    rw [ss.2.2.2.2.2, onScalar, BitVec.add_assoc]
    rfl
  have scalarAligned : (scalarEntry body).spAligned = true := by
    unfold Arm64.State.spAligned
    change (((runDecoded loadScalar body).sp &&& 15#64) == 0#64) = true
    rw [ss.2.1]
    exact grants.aligned
  have cc := coordinate_copy (scalarEntry body) scalarAligned grants.coordinateRead grants.saveU grants.saveX3
  have coordLive : (coordinateEntry body).status = .Running := cc.2.2.2.1.trans scalarLive
  obtain ⟨third, copyCoordinate⟩ := fragment_replay entry_bytes.2.2.1 onCoordinate (codeScalar loaded) coordLive
  have codeCoordinate {p : Arm64.Program} (code : p.CodeLoaded s.mem) := replay_keeps_other_image copyCoordinate
    (checkStraightLine_permitted entry_bytes.2.2.1) (codeScalar code)
  have onPoints : (coordinateEntry body).pc = base + 92 := by
    change (runDecoded loadCoordinate (scalarEntry body)).pc = _
    rw [cc.2.2.2.2, onCoordinate, BitVec.add_assoc]
    rfl
  have pointsLive : (pointEntry body).status = .Running := (entry_effect body grants).status.trans bodyLive
  obtain ⟨fourth, initPath⟩ := fragment_replay entry_bytes.2.2.2 onPoints (codeCoordinate loaded) pointsLive
  refine ⟨⟨first, save⟩, ⟨second, copyScalar⟩, ⟨third, copyCoordinate⟩, ⟨fourth, initPath⟩, ?_⟩
  intro p code
  exact replay_keeps_other_image initPath (checkStraightLine_permitted entry_bytes.2.2.2)
    (codeCoordinate code)

end Crypto.X25519.Ladder.ARM64
