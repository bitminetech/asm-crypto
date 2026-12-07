import Proofs.SHA512Blocks.ARM64FinalPreparation

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64
open Crypto.SHA512Blocks.ARM64 (Subcall PubliclyAgrees)

def finalOutput (s : Arm64.State) (length : Word) := emitDigest (digestStart (paddedFinal s length)) 8
def finalDone (s : Arm64.State) (length : Word) := finalReturned (finalOutput s length)

structure FinalPlacement (s : Arm64.State) (length : Word) : Prop where
  prepare : FinalPreparationGrants s length
  last : Subcall (shortEntry (paddedFinal s length)) 1#64
  digest : DigestOutputGrant (digestStart (paddedFinal s length))
  returnFrame : SeedFrameReturn .finalize s (finalReturning (finalOutput s length))

set_option maxRecDepth 8192 in
theorem final_replays {base length : Word} (s : Arm64.State) (g : FinalPlacement s length)
    (entry : s.pc = base) (code : (final base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedPath s (finalDone s length) ∧
      SeedFrameRestored s (finalReturning (finalOutput s length)) (finalDone s length) := by
  let prepared := paddedFinal s length
  let block := shortEntry prepared
  obtain ⟨first, padPC, alive, padCode⟩ := finalPreparation_replays s g.prepare entry code live
  obtain ⟨_, args, jump⟩ := shortEntry_replay padPC alive padCode
  have entered := shortEntry_effect prepared padPC
  have agreement : PubliclyAgrees block block := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, compress, _, forms, _⟩ := g.last.publicTrace g.last agreement
  have loaded : (final base).CodeLoaded block.mem := by
    rw [show block.mem = prepared.mem from entered.memory]
    exact padCode
  have finalCode : (final base).CodeLoaded (shortReturned prepared).mem := keepOtherCode compress forms loaded
  have digest := shortDigest_replays prepared padPC alive g.last finalCode g.digest
  have start := digestStart_pc prepared padPC g.last
  have emit := emitDigest_effect (digestStart prepared) g.digest 8 (by decide)
  have returnPC : (finalOutput s length).pc = base + 196#64 := by
    rw [show (finalOutput s length).pc = _ from emit.pc, if_pos rfl, start, BitVec.add_assoc]
    rfl
  obtain ⟨finish, frame⟩ := return_replays base s _ g.returnFrame returnPC (digest.keepCode finalCode) live
  obtain ⟨_, _, endPath, endForms⟩ := digest.trans finish
  have call := (LinkedPath.from args (linkLocal (checkStraightLine_permitted shortArgs_checked))).trans
    (LinkedPath.from jump (by decide +kernel))
  exact ⟨first.trans (call.trans ((LinkedPath.from compress (linkLocal forms)).trans
    (LinkedPath.from endPath (linkLocal endForms)))), frame⟩

end Crypto.SHA512Blocks.ARM64.Caller
