import Proofs.SHA512Blocks.ARM64ExtraFinalHandoff
import Proofs.SHA512Blocks.ARM64FinalClear
import Proofs.SHA512Blocks.ARM64FinalFrame
import Proofs.SHA512Blocks.ARM64FinalPadTrace
import Proofs.SHA512Blocks.ARM64UpdatePath
import Proofs.SHA512OneShot.ARM64LengthEncoding

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath linkedInstruction)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay SeedFrameGrants finalStarted seedSkipCode seedLengthRun seedLengthCode)
open Crypto.SHA512Blocks.ARM64 (Subcall PubliclyAgrees returned)
open Crypto.SHA512OneShot.ARM64 (PadInput padBlock padBlock_result padTraceCode_local padBranch_effect
  LengthGrants length_effect)

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.final
private theorem branch_checked : checkStraightLine final 80 seedSkipCode = true := by decide +kernel
private theorem length_checked : checkStraightLine final 128 seedLengthCode = true := by decide +kernel

def paddingBranch (s : Arm64.State) (length : Word) :=
  runDecoded seedSkipCode (padBlock (finalStarted s) (length.toNat % 128))

def extraReturned (s : Arm64.State) (length : Word) :=
  returned (extraEntry (paddingBranch s length)) 1

def beforeLength (s : Arm64.State) (length : Word) :=
  if length.toNat % 128 < 112 then paddingBranch s length else clearExtraBuffer (extraReturned s length)

def paddedFinal (s : Arm64.State) (length : Word) := seedLengthRun (beforeLength s length)

structure FinalPreparationGrants (s : Arm64.State) (length : Word) : Prop where
  frame : SeedFrameGrants s
  pad : PadInput (finalStarted s) length
  extra : 112 ≤ length.toNat % 128 → Subcall (extraEntry (paddingBranch s length)) 1#64
  clear : 112 ≤ length.toNat % 128 → ∀ i : Fin 14, (extraReturned s length).mem.canWrite
    ((extraReturned s length).readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  encode : LengthGrants (beforeLength s length) length

set_option maxRecDepth 8192 in
theorem finalThroughPad {base length : Word} (s : Arm64.State)
    (frame : SeedFrameGrants s) (padding : PadInput (finalStarted s) length)
    (entry : s.pc = base) (code : (final base).CodeLoaded s.mem) (live : s.status = .Running) :
    FinalReplay bytes base s (paddingBranch s length) ∧
      (paddingBranch s length).pc = base + (if length.toNat % 128 < 112 then 128#64 else 92#64) ∧
      (paddingBranch s length).status = .Running := by
  obtain ⟨start, beginPC, beginLive⟩ := start_replays base s frame entry code live
  have beginCode := start.keepCode code
  obtain ⟨es, native, _⟩ := finalPad_tracePublic length padding padding beginPC beginPC
    beginCode beginCode beginLive beginLive rfl rfl rfl
  have replay : FinalReplay bytes base (finalStarted s) (padBlock (finalStarted s) (length.toNat % 128)) :=
    ⟨_, es, native, padTraceCode_local _⟩
  have pad := padBlock_result (finalStarted s) length padding
  have padPC : (padBlock (finalStarted s) (length.toNat % 128)).pc = base + 80#64 := by
    rw [pad.pc, beginPC, BitVec.add_assoc]
    rfl
  have branch := padBranch_effect _ length pad.storedCount
  have running := branch.status.trans (pad.status.trans beginLive)
  have all := start.trans replay
  refine ⟨all.trans (FinalReplay.fragment branch_checked padPC (all.keepCode code) running), ?_, running⟩
  rw [show (paddingBranch s length).pc = _ from branch.pc, padPC]
  split <;> rw [BitVec.add_assoc] <;> rfl

set_option maxRecDepth 8192 in
theorem finalPreparation_replays {base length : Word} (s : Arm64.State) (g : FinalPreparationGrants s length)
    (entry : s.pc = base) (code : (final base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedPath s (paddedFinal s length) ∧ (paddedFinal s length).pc = base + 152#64 ∧
      (paddedFinal s length).status = .Running ∧ (final base).CodeLoaded (paddedFinal s length).mem := by
  obtain ⟨path, branchPC, branchLive⟩ := finalThroughPad s g.frame g.pad entry code live
  let b := paddingBranch s length
  have branchText := path.keepCode code
  have linked : LinkedPath s b := by
    obtain ⟨_, _, p, forms⟩ := path
    exact LinkedPath.from p (linkLocal forms)
  have through : LinkedPath s (beforeLength s length) ∧ (beforeLength s length).pc = base + 128#64 ∧
      (beforeLength s length).status = .Running ∧ (final base).CodeLoaded (beforeLength s length).mem := by
    by_cases short : length.toNat % 128 < 112
    · have done : beforeLength s length = b := if_pos short
      rw [done]
      exact ⟨linked, branchPC.trans (congrArg (base + ·) (if_pos short)), branchLive, branchText⟩
    · have long : 112 ≤ length.toNat % 128 := by omega
      have site : b.pc = base + 92#64 := branchPC.trans (congrArg (base + ·) (if_neg short))
      have call := extraEntry_effect b site
      obtain ⟨_, next⟩ := extraEntry_replays site branchLive branchText
      have admitted := g.extra long
      have agreement : PubliclyAgrees (extraEntry b) (extraEntry b) := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      obtain ⟨_, _, run, _, forms, _⟩ := admitted.publicTrace admitted agreement
      have result := admitted.result
      have left : (extraReturned s length).pc = base + 108#64 := result.returns.trans call.link
      have ready : (extraReturned s length).status = .Running := result.running.trans admitted.alive
      have loaded : (final base).CodeLoaded (extraEntry b).mem := by
        rw [call.memory]
        exact branchText
      have backText : (final base).CodeLoaded (extraReturned s length).mem := keepOtherCode run forms loaded
      obtain ⟨clear, clearPC, clearLive⟩ := clearExtra_replays _ left backText ready (g.clear long)
      have clearText := clear.keepCode backText
      obtain ⟨_, _, zero, zeroForms⟩ := clear
      have whole := linked.trans ((LinkedPath.from next (by decide +kernel)).trans
        ((LinkedPath.from run (linkLocal forms)).trans (LinkedPath.from zero (linkLocal zeroForms))))
      have done : beforeLength s length = clearExtraBuffer (extraReturned s length) := if_neg short
      rw [done]
      exact ⟨whole, clearPC, clearLive, clearText⟩
  obtain ⟨surgery, position, alive, mapped⟩ := through
  have encoded := length_effect (beforeLength s length) length g.encode
  have running := encoded.status.trans alive
  have finish : FinalReplay bytes base (beforeLength s length) (paddedFinal s length) :=
    FinalReplay.fragment length_checked position mapped running
  have loaded := finish.keepCode mapped
  obtain ⟨_, _, body, forms⟩ := finish
  refine ⟨surgery.trans (LinkedPath.from body (linkLocal forms)), ?_, running, loaded⟩
  rw [show (paddedFinal s length).pc = _ from encoded.pc, position, BitVec.add_assoc]
  rfl

end Crypto.SHA512Blocks.ARM64.Caller
