import Proofs.AES128GHASH.ARM64.Block
import Proofs.AES128GHASH.ARM64.NativeInner

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64

def blockCode := (prepareFull ++ innerCode 128) ++ saveProduct

theorem block_code_local : blockCode.all localInstruction = true := by
  simp [blockCode, checkStraightLine_permitted outer_code_bound.2.2.2.1,
    inner_code_local 128, checkStraightLine_permitted outer_code_bound.2.2.2.2.1]

theorem block_replay {base : BitVec 64} (s : Arm64.State)
    (here : s.pc = base + 0x50#64) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem) (constant : hasReduction s)
    (read : readPair s (s.readReg64 .x2)) :
    ∃ trace, Replay (image base) s blockCode trace (runBlock s) := by
  let ready := runDecoded prepareFull s
  let block := runMultiply ready 128
  obtain ⟨_, _, _, _, _, _, readyCount, readyReduction, _, _, readyStatus, readyMove, _⟩ :=
    prepare_effect s read
  have readyConst : hasReduction ready := readyReduction.trans constant
  have readyPC : ready.pc = base + 0x7c#64 := by rw [readyMove, here, BitVec.add_assoc]; rfl
  have readyLive : ready.status = .Running := readyStatus.trans live
  obtain ⟨before, pre⟩ := fragment_replay outer_code_bound.2.2.2.1 here loaded readyLive
  have readyCode := pre.keeps_code (checkStraightLine_permitted outer_code_bound.2.2.2.1) loaded
  obtain ⟨middle, mult, _⟩ := inner_replay ready 128 readyConst readyCount (by decide) readyPC readyLive readyCode
  have productPC : block.pc = base + 0xb4#64 := by
    have move := (multiply_effect ready readyConst 128 128 (by decide) (by decide) readyCount).2.2.2.2.2.1
    rw [show block.pc = _ from move, readyPC, if_pos (by decide), BitVec.add_assoc]
    rfl
  have savedLive : (runDecoded saveProduct block).status = .Running :=
    (save_effect block).2.2.2.2.2.1.trans mult.done_running
  obtain ⟨endTrace, finish⟩ := fragment_replay outer_code_bound.2.2.2.2.1 productPC
    (mult.keeps_code (inner_code_local 128) readyCode) savedLive
  exact ⟨_, (pre.append mult).append finish⟩

#print axioms block_replay
end AES128GHASH.ARM64
