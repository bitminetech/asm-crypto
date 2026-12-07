import Proofs.SHA512Blocks.ARM64UpdatePrelude
import Proofs.SHA512Blocks.ARM64UpdateAdmission
import Proofs.SHA512Blocks.ARM64UpdateTailTrace
import Proofs.Ed25519PublicKey.ARM64LinkedCore

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath linkedInstruction)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_codeLoaded checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.SHA512Blocks.ARM64 (PubliclyAgrees returned)

theorem linkLocal {code : List Arm64.Instr} (forms : code.all localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i inside
  simp [linkedInstruction, List.all_eq_true.mp forms i inside]

theorem keepOtherCode {image other : Arm64.Program} {s out : Arm64.State} {code events}
    (replay : Replay image s code events out) (forms : code.all localInstruction = true)
    (loaded : other.CodeLoaded s.mem) : other.CodeLoaded out.mem := by
  induction replay with
  | nil => exact loaded
  | @step s _ i _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at forms
    exact ih forms.2 (local_codeLoaded i forms.1 s loaded)

def afterBlocks (s : Arm64.State) :=
  let gate := updateGate s
  if gate.readReg64 .x2 = 0#64 then gate else returned (fullEntry gate) (gate.readReg64 .x2).toNat

structure BlockDispatchGrants (base : Word) (s : Arm64.State) : Prop where
  aligned : (updateGate s).spAligned = true
  write : (updateGate s).mem.canWrite ((updateGate s).sp + 96#64) 8 = true
  borrow : FullBorrow base (updateGate s)

set_option maxRecDepth 8192 in
theorem updateThroughBlocks {base length : Word} (s : Arm64.State)
    (rights : UpdatePreludeGrants s length)
    (call : (updateGate s).readReg64 .x2 ≠ 0#64 → BlockDispatchGrants base s)
    (entry : s.pc = base) (text : (update base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedPath s (afterBlocks s) ∧ (afterBlocks s).pc = base + 180#64 ∧
      (afterBlocks s).status = .Running ∧ (update base).CodeLoaded (afterBlocks s).mem := by
  let gate := updateGate s
  obtain ⟨prelude, atGate, count, running⟩ := updatePrelude_replays s rights entry text live
  have gateText := prelude.keepCode text
  have start : LinkedPath s gate := by
    obtain ⟨_, _, p, forms⟩ := prelude
    exact LinkedPath.from p (linkLocal forms)
  by_cases empty : gate.readReg64 .x2 = 0#64
  · have len : length >>> 7 = 0#64 := count.symm.trans empty
    have cursor := atGate.trans (congrArg (base + ·) (if_pos len))
    have finalState : afterBlocks s = gate := if_pos empty
    rw [finalState]
    exact ⟨start, cursor, running, gateText⟩
  · have grants := call empty
    have enough : length >>> 7 ≠ 0#64 := fun zero => empty (count.trans zero)
    have cursor := atGate.trans (congrArg (base + ·) (if_neg enough))
    have direct := direct_effect gate cursor grants.aligned grants.write
    obtain ⟨_, prep, branch⟩ := direct_replays gate cursor running grants.aligned grants.write gateText
    have admitted := grants.borrow.admits cursor running grants.aligned grants.write
    let block := fullEntry gate
    have same : PubliclyAgrees block block := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨_, _, body, _, forms, _⟩ := admitted.publicTrace admitted same
    have path := start.trans ((LinkedPath.from prep (linkLocal (checkStraightLine_permitted fullArgs_checked))).trans
      ((LinkedPath.from branch (by decide +kernel)).trans (LinkedPath.from body (linkLocal forms))))
    have result := admitted.result
    have returnedPC := result.returns.trans direct.link
    have returnedLive := result.running.trans (direct.status.trans running)
    have finalState : afterBlocks s = returned block (gate.readReg64 .x2).toNat := if_neg empty
    have linkedText : (update base).CodeLoaded block.mem := by
      have atCall := prep.keeps_code (checkStraightLine_permitted fullArgs_checked) gateText
      rw [show block.mem = (fullSite gate).mem from (branch_effect (fullSite gate) 368#64).memory]
      exact atCall
    rw [finalState]
    exact ⟨path, returnedPC, returnedLive, keepOtherCode body forms linkedText⟩

theorem update_replays {base length : Word} (s : Arm64.State)
    (rights : UpdatePreludeGrants s length)
    (call : (updateGate s).readReg64 .x2 ≠ 0#64 → BlockDispatchGrants base s)
    (copy : UpdateTailGrants s (afterBlocks s) (length.toNat % 128))
    (entry : s.pc = base) (text : (update base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedPath s (updateReturned (afterBlocks s) (length.toNat % 128)) ∧
      SeedFrameRestored s (updateReady (afterBlocks s) (length.toNat % 128))
        (updateReturned (afterBlocks s) (length.toNat % 128)) := by
  obtain ⟨head, tailPC, tailLive, tailText⟩ := updateThroughBlocks s rights call entry text live
  obtain ⟨finish, frame⟩ := updateTail_replays s (afterBlocks s) (length.toNat % 128) copy tailPC tailText tailLive live
  obtain ⟨_, _, tail, forms⟩ := finish
  exact ⟨head.trans (LinkedPath.from tail (linkLocal forms)), frame⟩

end Crypto.SHA512Blocks.ARM64.Caller
