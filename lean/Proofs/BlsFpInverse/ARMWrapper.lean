import Proofs.BlsFpInverse.ARMLinked

namespace Crypto.BlsFpInverse.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64
  (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

def wrapperImage := routineImage arm64Instructions

abbrev Checked (off : Nat) (ops : List Instr) := checkStraightLine wrapperImage off ops = true

def exit : List Instr := wrapperCode.drop 12

theorem enter_checked : Checked 0 enter := by decide +kernel

theorem exit_checked : Checked 48 exit := by decide +kernel

theorem call_checked : decodeAt wrapperImage 44 = some powerCall := by decide +kernel

theorem wrapper_fragment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (checked : Checked off ops) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .inverse).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    ∃ trace, Replay (imageAt base .inverse) s ops trace (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s trace (runDecoded ops s) := by
  obtain ⟨trace, replay⟩ := fragment_replay checked pc loaded live
  exact ⟨trace, replay, replay_linked (routine := Image.inverse) replay (checkStraightLine_permitted checked)⟩

private theorem wrapper_fetch {base : Address} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) :
    (imageAt base .inverse).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((wrapperImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

theorem wrapper_step {base : Address} {s : State} {off : Nat} {op : Instr}
    (allowed : Operation op) (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) (loaded : (imageAt base .inverse).CodeLoaded s.mem)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have declared := wrapper_fetch pc fits decoded
  exact .step (routine := Image.inverse) allowed live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ next)

end Crypto.BlsFpInverse.ARM64
