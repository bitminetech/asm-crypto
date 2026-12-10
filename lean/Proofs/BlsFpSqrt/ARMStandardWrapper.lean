import Proofs.BlsFpSqrt.ARMStandardCalls
import Proofs.BlsFpSqrt.ARMCompare
import Proofs.BlsFpSqrt.ARMReturn
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Crypto.BlsFpSqrt.ARM64 (compare success failure)
open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64
  (Replay routineImage decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)

def wrapperImage := routineImage Crypto.BlsFpSqrt.Standard.arm64Instructions

abbrev Checked (off : Nat) (ops : List Instr) := checkStraightLine wrapperImage off ops = true

theorem fragments_checked :
    Checked 0 enter ∧ Checked 0x38 squareSetup ∧ Checked 0x48 compare ∧
      Checked 0xa4 success ∧ Checked 0xe8 failure := by
  decide +kernel

theorem calls_checked :
    decodeAt wrapperImage 0x34 = some powerCall ∧
      decodeAt wrapperImage 0x44 = some squareCall ∧
      decodeAt wrapperImage 0xa0 = some (.bCond .NE 72#64) := by
  decide +kernel

theorem wrapper_fragment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (checked : Checked off ops) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .sqrt).CodeLoaded s.mem) (live : (runDecoded ops s).status = .Running) :
    ∃ trace, Replay (imageAt base .sqrt) s ops trace (runDecoded ops s) ∧
      LinkedExecution (imageAt base) s trace (runDecoded ops s) := by
  obtain ⟨trace, replay⟩ := fragment_replay checked pc loaded live
  exact ⟨trace, replay, replay_linked (routine := Image.sqrt) replay (checkStraightLine_permitted checked)⟩

private theorem wrapper_fetch {base : Address} {s : State} {off : Nat} {op : Instr}
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) :
    (imageAt base .sqrt).fetch s.pc = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change ((wrapperImage base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact decoded

theorem wrapper_step {base : Address} {s : State} {off : Nat} {op : Instr}
    (allowed : Operation op) (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt wrapperImage off = some op) (loaded : (imageAt base .sqrt).CodeLoaded s.mem)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have declared := wrapper_fetch pc fits decoded
  exact .step (routine := Image.sqrt) allowed live declared
    (loaded_fetch_of_fetch loaded declared) (.nil _ next)

end Crypto.BlsFpSqrt.ARM64.Standard
