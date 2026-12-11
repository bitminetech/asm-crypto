import Proofs.SHA512Update.ARM64CallSites
import Proofs.SHA512Update.ARM64Tail
import Proofs.SHA512Blocks.ARM64UpdateTailView

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay LinkedPath)
open Crypto.SHA512Blocks.ARM64 (returned argumentBlocks snapshot CompressionResult)
open Crypto.SHA512Blocks.ARM64.Caller (FullBorrow fullEntry direct_effect compressionTailRegisters UpdateTailGrants updateReturned)

theorem no_buffer_direct {base : Word} {entry : Arm64.State}
    (opening : Opening base entry) (descriptor : DescriptorPlacement entry)
    (empty : fill entry = 0#64) (nonempty : messageCount entry >>> 7 ≠ 0#64)
    (aligned : (tailOnly entry).spAligned = true)
    (writable : (tailOnly entry).mem.canWrite ((tailOnly entry).sp + 96#64) 8 = true)
    (borrow : FullBorrow base (tailOnly entry)) :
    let s := tailOnly entry
    let n := messageCount entry >>> 7
    let c := fullEntry s
    let out := returned c n.toNat
    LinkedPath entry out ∧ out.pc = base + 180#64 ∧
      c.readReg64 .x0 = entry.readReg64 .x0 ∧ c.readReg64 .x1 = messageStart entry ∧
      c.mem.read64 (c.readReg64 .x2) = n ∧
      CompressionResult c out (argumentBlocks (snapshot c n)) ∧
      (program base).CodeLoaded out.mem ∧ out.status = .Running ∧
      out.readReg64 .x19 = entry.readReg64 .x0 ∧
      out.readReg64 .x20 = messageStart entry + (n <<< 7) ∧
      out.readReg64 .x21 = messageCount entry := by
  let pre := described_replays opening descriptor
  let s := tailOnly entry
  have pos : (described entry).pc = base + 148#64 := by rw [pre.cursor, if_pos empty]
  obtain ⟨⟨_, step⟩, gate, pc⟩ := routeBlocks pos pre.live pre.text
  rw [pre.remaining, if_neg nonempty] at pc
  have count : s.readReg64 .x2 = messageCount entry >>> 7 :=
    gate.count.trans (congrArg (fun x : Word => x >>> (7 : Nat)) pre.remaining)
  have run := gate.status.trans pre.live
  have image := step.keepsCode pre.text
  obtain ⟨_, a, _, expect, _, _⟩ := direct_matched pc pc run run image image rfl rfl rfl rfl
    aligned aligned writable writable borrow borrow
  have effect := direct_effect s pc aligned writable
  have path : LinkedPath entry (returned (fullEntry s) (s.readReg64 .x2).toNat) :=
    pre.path.trans ((show LinkedPath (described entry) s from ⟨_, step⟩).trans ⟨_, a⟩)
  have registers := compressionTailRegisters s (borrow.admits pc run aligned writable)
  have nextSource := registers.source.trans (congrArg (fun p : Word => p + (s.readReg64 .x2 <<< 7))
    (gate.source.trans pre.source))
  have gotContext := registers.context.trans (gate.context.trans pre.context)
  have gotLength := registers.length.trans (gate.length.trans pre.remaining)
  refine ⟨?_, ?_, effect.context.trans (gate.context.trans pre.context),
    effect.data.trans (gate.source.trans pre.source), effect.count.trans count, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← count]
    exact path
  · rw [← count]
    exact expect.returns.trans effect.link
  · rw [← count]
    exact expect
  · rw [← count]
    exact a.keepsCode image
  · rw [← count]
    exact expect.running.trans (effect.status.trans run)
  · rw [← count]
    exact gotContext
  · rw [← count]
    exact nextSource
  · rw [← count]
    exact gotLength

theorem no_buffer_direct_returns {base : Word} {entry : Arm64.State} {r : Nat}
    (opening : Opening base entry) (descriptor : DescriptorPlacement entry)
    (empty : fill entry = 0#64) (nonempty : messageCount entry >>> 7 ≠ 0#64)
    (aligned : (tailOnly entry).spAligned = true)
    (writable : (tailOnly entry).mem.canWrite ((tailOnly entry).sp + 96#64) 8 = true)
    (borrow : FullBorrow base (tailOnly entry))
    (grants : UpdateTailGrants entry
      (returned (fullEntry (tailOnly entry)) (messageCount entry >>> 7).toNat) r) :
    let n := messageCount entry >>> 7
    let c := fullEntry (tailOnly entry)
    let tail := returned c n.toNat
    let out := updateReturned tail r
    LinkedPath entry out ∧ Crypto.SHA512Blocks.ARM64.Caller.OrdinaryABI entry out ∧
      CompressionResult c tail (argumentBlocks (snapshot c n)) ∧
      (∀ i : Fin r, out.mem.read8 (entry.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
        tail.mem.read8 (messageStart entry + (n <<< 7) + BitVec.ofNat 64 i.val)) ∧
      (∀ p, r ≤ (p - (entry.readReg64 .x0 + 72#64)).toNat → out.mem.cells p = tail.mem.cells p) := by
  obtain ⟨ran, atTail, _, _, _, core, text, live, context, source, _⟩ :=
    no_buffer_direct opening descriptor empty nonempty aligned writable borrow
  have result := tail_returns grants atTail text live opening.live
  refine ⟨ran.trans result.path, result.abi, core, ?_, ?_⟩
  · intro i
    have copied := result.bytes i
    rw [context, source] at copied
    exact copied
  · intro p outside
    apply result.outside
    rwa [context]

end Crypto.SHA512Update.ARM64
