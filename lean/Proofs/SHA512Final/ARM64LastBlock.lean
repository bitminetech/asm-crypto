import Proofs.SHA512Final.ARM64Length
import Proofs.SHA512Blocks.ARM64FinalPath

namespace Crypto.SHA512Final.ARM64

open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.ARM64 (finalStarted seedLengthRun)
open Crypto.SHA512Blocks.ARM64 (Subcall)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.SHA512OneShot.ARM64 (length_effect)

def lastEntry (s : Arm64.State) (input : Input) :=
  shortEntry (paddedFinal s input.count)

set_option maxRecDepth 8192 in
theorem preparation_grants {base s input} (entry : BorrowEntry base s input)
    (tail : TailLoaded s input) : FinalPreparationGrants s input.count := by
  have opening := opening_replays entry.toOpeningEntry
  refine ⟨frameGrants entry.toOpeningEntry, opening.grants, ?_,
    (before_length_replays entry tail).2, length_grants entry tail⟩
  intro long
  exact (extra_borrow entry tail long).2

set_option maxRecDepth 8192 in
theorem last_block {base s input} (entry : BorrowEntry base s input) (tail : TailLoaded s input) :
    BlocksSite base s (lastEntry s input) ∧ Subcall (lastEntry s input) 1#64 := by
  let padded := paddedFinal s input.count
  let next := lastEntry s input
  have preparation := preparation_grants entry tail
  obtain ⟨through, position, live, code⟩ := finalPreparation_replays s preparation entry.pc entry.text entry.live
  have state := length_state entry tail
  have len := length_effect (beforeLength s input.count) input.count preparation.encode
  obtain ⟨_, args, jump⟩ := shortEntry_replay position live code
  have effect := shortEntry_effect padded position
  have path := (LinkedPath.from args (linkLocal (checkStraightLine_permitted shortArgs_checked))).trans
    (LinkedPath.from jump (by decide +kernel))
  have pc : next.pc = base + 704#64 := by
    rw [show next.pc = _ from effect.target, BitVec.add_assoc]
    rfl
  have count : next.readReg64 .x2 = base + 2344#64 := by
    rw [show next.readReg64 .x2 = _ from effect.countPointer, BitVec.add_assoc]
    rfl
  have site : BlocksSite base s next :=
    ⟨through.trans path, effect.status.trans live, pc,
      effect.stack.trans (len.stack.trans state.stack),
      effect.context.trans (len.context.trans state.context),
      effect.data.trans (len.buffer.trans state.buffer), count⟩
  exact ⟨site, borrow_replays entry site⟩

end Crypto.SHA512Final.ARM64
