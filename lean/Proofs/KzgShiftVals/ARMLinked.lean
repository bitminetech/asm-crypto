import Proofs.KzgShiftVals.ARMControl

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

theorem wrapper_fragment {base : Word} {s : State} {off : Nat} {ops : List Instr}
    (checked : checkStraightLine image off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    ∃ events, Replay (imageAt base .shift) s ops events (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s events (runDecoded ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded live
  exact ⟨events, replay, replay_linked (routine := Image.shift) replay (checkStraightLine_permitted checked)⟩

theorem declared_wrapper {base : Word} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64) (decoded : decodeAt image off = some op) :
    (imageAt base .shift).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

theorem wrapper_step {base : Word} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64) (decoded : decodeAt image off = some op)
    (loaded : (imageAt base .shift).CodeLoaded s.mem) (live : s.status = .Running)
    (operation : Operation op) (retires : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have site := declared_wrapper pc fits decoded
  exact .step (routine := Image.shift) operation live site (loaded_fetch_of_fetch loaded site) (.nil _ retires)

end Crypto.Kzg.ShiftVals.ARM64
