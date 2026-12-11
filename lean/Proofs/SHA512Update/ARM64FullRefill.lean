import Proofs.SHA512Update.ARM64ShortRefill
import Proofs.SHA512Update.ARM64BufferAdmission

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay LinkedPath)
open Crypto.SHA512Blocks.ARM64.Caller (linkLocal)
open Crypto.SHA512Blocks.ARM64 (returned CompressionResult argumentBlocks snapshot)
open Crypto.SHA512OneShot.ARM64 (CopyGrants copyBuffer_data copyPrefix copyPrefix_effect seedCopyCode)
open Crypto.SHA512Block.ARM64 (seedCopyTest seedCopyTest_effect)

structure FullRefillPlacement (base : Word) (s : Arm64.State) (n : Nat) : Prop where
  pc : s.pc = base + 64#64
  live : s.status = .Running
  text : (program base).CodeLoaded s.mem
  copy : CopyGrants (refillStarted s) n
  complete : 128 ≤ ((refillCopied s n).readReg64 .x22).toNat
  buffer : BufferGrants base (refillRouted s n)

theorem full_refill_compression {base : Word} {s : Arm64.State} {n : Nat}
    (g : FullRefillPlacement base s n) :
    let c := BufferSite.refill.enter (refillRouted s n)
    let out := returned c 1
    LinkedPath s out ∧ CompressionResult c out (argumentBlocks (snapshot c 1#64)) ∧
      out.pc = base + 140#64 ∧ out.status = .Running ∧ (program base).CodeLoaded out.mem := by
  let start := refillStarted s
  let copied := refillCopied s n
  let gate := refillRouted s n
  have args := refill_effect s
  have startPC : start.pc = base + 96#64 := by
    change (runDecoded refillSetup s).pc = _
    rw [args.cursor, g.pc, BitVec.add_assoc]
    rfl
  have startLive : start.status = .Running := args.status.trans g.live
  obtain ⟨_, _, argPath, argForms⟩ := refill_replay s g.pc g.text g.live
  have startText := argPath.keeps_code argForms g.text
  obtain ⟨_, copyPath, _⟩ :=
    refill_copy_matched g.copy g.copy startPC startPC startText startText startLive startLive rfl rfl rfl
  have copForms : (seedCopyCode n ++ seedCopyTest).all Crypto.Poly1305.ARM64.localInstruction = true := by
    simp only [List.all_append, Crypto.SHA512OneShot.ARM64.seedCopyCode_local, Bool.true_and]
    decide +kernel
  have before := (LinkedReplay.from argPath (linkLocal argForms)).append (LinkedReplay.from copyPath (linkLocal copForms))
  have copiedPC : copied.pc = base + 116#64 := by
    have pos := (copyBuffer_data start n g.copy).1
    change (Crypto.SHA512OneShot.ARM64.copyBuffer start n).pc = _
    rw [pos, startPC, BitVec.add_assoc]
    rfl
  have copiedLive : copied.status = .Running :=
    (seedCopyTest_effect (copyPrefix start n)).status.trans
      ((copyPrefix_effect start n g.copy n (by omega)).status.trans startLive)
  have cut := refill_gate_effect copied
  have gateLive : gate.status = .Running := cut.2.2.2.2.trans copiedLive
  obtain ⟨_, branch⟩ := fragment_replay refill_gate_checked copiedPC (before.keepsCode g.text) gateLive
  have all := before.append (LinkedReplay.from branch (linkLocal (checkStraightLine_permitted refill_gate_checked)))
  have gatePC : gate.pc = base + 124#64 := by
    change (runDecoded refillGate copied).pc = _
    rw [cut.1, if_neg (Nat.not_lt.mpr g.complete), copiedPC, BitVec.add_assoc]
    rfl
  have place : gate.pc = base + BitVec.ofNat 64 BufferSite.refill.offset := gatePC
  have text := all.keepsCode g.text
  have sub := BufferSite.refill.subcall g.buffer place gateLive
  have entry := BufferSite.refill.enter_effect gate place
  obtain ⟨_, a, _, result, _⟩ :=
    BufferSite.refill.matched place place gateLive gateLive text text rfl rfl sub sub
  exact ⟨⟨_, all.append a⟩, result, result.returns.trans entry.link,
    result.running.trans (entry.status.trans gateLive), a.keepsCode text⟩

end Crypto.SHA512Update.ARM64
