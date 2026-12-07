import Proofs.SHA512Blocks.ARM64FinalHandoff
import Proofs.SHA512OneShot.ARM64FinalClear

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_canWrite)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay)
open Crypto.SHA512OneShot.ARM64 (clearIndex clearWord clearPrefix clearPrefix_effect clearWord_effect)

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.final
private theorem index_checked : checkStraightLine final 108 clearIndex = true := by decide +kernel
private theorem clear_checked : checkStraightLine final 112 clearWord = true := by decide +kernel

def clearExtraBuffer (s : Arm64.State) := clearPrefix (runDecoded clearIndex s) 14

set_option maxRecDepth 8192 in
private theorem clearPrefix_replays {base : Word} (s : Arm64.State)
    (pc : s.pc = base + 112#64) (code : (final base).CodeLoaded s.mem)
    (live : s.status = .Running) (zero : s.readReg64 .x10 = 0#64)
    (write : ∀ i : Fin 14, s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fit : n ≤ 14) : FinalReplay bytes base s (clearPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s live, rfl⟩
  | succ n ih =>
    let before := clearPrefix s n
    let i : Fin 14 := ⟨n, by omega⟩
    have start := ih (by omega)
    have prior := clearPrefix_effect s zero write n (by omega)
    have address : before.mem.canWrite (before.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [show before.mem = _ from prior.memory, show before.readReg64 .x21 = _ from prior.buffer, writeWords_canWrite]
      exact write i
    have step := clearWord_effect before i prior.index address
    have spot : before.pc = base + 112#64 := by
      rw [show before.pc = _ from prior.cursor, if_neg (by omega), BitVec.add_zero, pc]
    exact start.trans (FinalReplay.fragment clear_checked spot (start.keepCode code)
      (step.status.trans (prior.status.trans live)))

theorem clearExtra_replays {base : Word} (s : Arm64.State) (pc : s.pc = base + 108#64)
    (code : (final base).CodeLoaded s.mem) (live : s.status = .Running)
    (write : ∀ i : Fin 14, s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    FinalReplay bytes base s (clearExtraBuffer s) ∧
      (clearExtraBuffer s).pc = base + 128#64 ∧ (clearExtraBuffer s).status = .Running := by
  let indexed := runDecoded clearIndex s
  have count : indexed.readReg64 .x10 = 0#64 := rfl
  have indexPC : indexed.pc = base + 112#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have indexLive : indexed.status = .Running := live
  have indexWrite : ∀ i : Fin 14, indexed.mem.canWrite
      (indexed.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    exact write i
  have start := FinalReplay.fragment index_checked pc code indexLive
  have loop := clearPrefix_replays indexed indexPC (start.keepCode code) indexLive count indexWrite 14 (by decide)
  have done := clearPrefix_effect indexed count indexWrite 14 (by decide)
  refine ⟨start.trans loop, ?_, done.status.trans indexLive⟩
  rw [show (clearExtraBuffer s).pc = _ from done.cursor, indexPC, if_pos rfl, BitVec.add_assoc]
  rfl

end Crypto.SHA512Blocks.ARM64.Caller
