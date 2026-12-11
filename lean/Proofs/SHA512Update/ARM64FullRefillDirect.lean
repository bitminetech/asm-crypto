import Proofs.SHA512Update.ARM64FullRefillUnaligned
import Proofs.SHA512Update.ARM64Direct

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.SHA512Blocks.ARM64 (returned argumentBlocks snapshot CompressionResult)
open Crypto.SHA512Blocks.ARM64.Caller
  (FullBorrow fullEntry direct_effect compressionTailRegisters OrdinaryABI UpdateTailGrants updateReturned)

abbrev refillDirectGate (s : Arm64.State) (refill : Nat) :=
  runDecoded alignmentGate (refillAlignedState s refill)

abbrev refillDirectCall (s : Arm64.State) (refill : Nat) :=
  runDecoded blockGate (refillDirectGate s refill)

theorem full_refill_direct_gate {base : Word} {s : Arm64.State} {refill : Nat}
    (opening : Opening base s) (descriptor : DescriptorPlacement s)
    (refillPlace : FullRefillPlacement base (described s) refill)
    (aligned : (refillAlignedState s refill).readReg64 .x20 &&& 7#64 = 0#64) :
    let gate := refillDirectGate s refill
    LinkedPath s gate ∧ gate.pc = base + 148#64 ∧ gate.status = .Running ∧
      (program base).CodeLoaded gate.mem := by
  let q := refillAlignedState s refill
  let gate := refillDirectGate s refill
  have first := described_replays opening descriptor
  obtain ⟨refillPath, _, refillPC, refillLive, refillText, _⟩ := full_refill_resume refillPlace
  have routed := routeAligned refillPC refillLive refillText
  have gatePC : gate.pc = base + 148#64 := by
    have pc := routed.2
    rw [if_pos aligned] at pc
    exact pc
  have effect := alignment_effect q
  have live : gate.status = .Running := effect.2.2.2.2.trans refillLive
  have text : (program base).CodeLoaded gate.mem := by
    change (program base).CodeLoaded (runDecoded alignmentGate q).mem
    rw [effect.2.2.2.1]
    exact refillText
  exact ⟨first.path.trans (refillPath.trans routed.1), gatePC, live, text⟩

theorem full_refill_direct_core {base : Word} {s : Arm64.State} {refill : Nat}
    (opening : Opening base s) (descriptor : DescriptorPlacement s)
    (refillPlace : FullRefillPlacement base (described s) refill)
    (aligned : (refillAlignedState s refill).readReg64 .x20 &&& 7#64 = 0#64)
    (nonempty : (refillDirectGate s refill).readReg64 .x21 >>> 7 ≠ 0#64)
    (stackAligned : (refillDirectCall s refill).spAligned = true)
    (writable : (refillDirectCall s refill).mem.canWrite ((refillDirectCall s refill).sp + 96#64) 8 = true)
    (borrow : FullBorrow base (refillDirectCall s refill)) :
    let gate := refillDirectGate s refill
    let n := gate.readReg64 .x21 >>> 7
    let c := fullEntry (refillDirectCall s refill)
    let t := returned c n.toNat
    LinkedPath s t ∧ CompressionResult c t (argumentBlocks (snapshot c n)) ∧
      t.pc = base + 180#64 ∧ t.status = .Running ∧ (program base).CodeLoaded t.mem ∧
      t.readReg64 .x19 = gate.readReg64 .x19 ∧ t.readReg64 .x20 = gate.readReg64 .x20 + (n <<< 7) ∧
      t.readReg64 .x21 = gate.readReg64 .x21 := by
  let gate := refillDirectGate s refill
  let count := gate.readReg64 .x21 >>> 7
  let call := refillDirectCall s refill
  let c := fullEntry call
  let t := returned c count.toNat
  obtain ⟨before, gatePC, live, text⟩ := full_refill_direct_gate opening descriptor refillPlace aligned
  obtain ⟨⟨_, gatePath⟩, view, pc⟩ := routeBlocks gatePC live text
  rw [if_neg nonempty] at pc
  have callLive := view.status.trans live
  have callText := gatePath.keepsCode text
  obtain ⟨_, compression, _, digest, _, _⟩ := direct_matched pc pc callLive callLive callText callText
    rfl rfl rfl rfl stackAligned stackAligned writable writable borrow borrow
  have size : call.readReg64 .x2 = count := view.count
  have core : CompressionResult c t (argumentBlocks (snapshot c count)) := by
    change CompressionResult c (returned c count.toNat) (argumentBlocks (snapshot c count))
    rw [← size]
    exact digest
  have into := direct_effect call pc stackAligned writable
  have atTail : t.pc = base + 180#64 := core.returns.trans into.link
  have ready : t.status = .Running := core.running.trans (into.status.trans callLive)
  have image : (program base).CodeLoaded t.mem := by
    change (program base).CodeLoaded (returned c count.toNat).mem
    rw [← size]
    exact compression.keepsCode callText
  have ran : LinkedPath call t := by
    change LinkedPath call (returned c count.toNat)
    rw [← size]
    exact ⟨_, compression⟩
  have regs := compressionTailRegisters call (borrow.admits pc callLive stackAligned writable)
  have ctx : t.readReg64 .x19 = gate.readReg64 .x19 := by
    change (returned c count.toNat).readReg64 .x19 = _
    rw [← size]
    exact regs.context.trans view.context
  have src : t.readReg64 .x20 = gate.readReg64 .x20 + (count <<< 7) := by
    change (returned c count.toNat).readReg64 .x20 = _
    rw [← size]
    exact regs.source.trans (congrArg (fun p : Word => p + (call.readReg64 .x2 <<< 7)) view.source)
  have remainder : t.readReg64 .x21 = gate.readReg64 .x21 := by
    change (returned c count.toNat).readReg64 .x21 = _
    rw [← size]
    exact regs.length.trans view.length
  exact ⟨before.trans ((show LinkedPath gate call from ⟨_, gatePath⟩).trans ran),
    core, atTail, ready, image, ctx, src, remainder⟩

theorem full_refill_direct_returns {base : Word} {s : Arm64.State} {refill r : Nat}
    (opening : Opening base s) (descriptor : DescriptorPlacement s)
    (refillPlace : FullRefillPlacement base (described s) refill)
    (aligned : (refillAlignedState s refill).readReg64 .x20 &&& 7#64 = 0#64)
    (nonempty : (refillDirectGate s refill).readReg64 .x21 >>> 7 ≠ 0#64)
    (stackAligned : (refillDirectCall s refill).spAligned = true)
    (writable : (refillDirectCall s refill).mem.canWrite ((refillDirectCall s refill).sp + 96#64) 8 = true)
    (borrow : FullBorrow base (refillDirectCall s refill))
    (grants : UpdateTailGrants s
      (returned (fullEntry (refillDirectCall s refill)) ((refillDirectGate s refill).readReg64 .x21 >>> 7).toNat) r) :
    let gate := refillDirectGate s refill
    let n := gate.readReg64 .x21 >>> 7
    let c := fullEntry (refillDirectCall s refill)
    let t := returned c n.toNat
    let out := updateReturned t r
    LinkedPath s out ∧ OrdinaryABI s out ∧ CompressionResult c t (argumentBlocks (snapshot c n)) ∧
      (∀ i : Fin r, out.mem.read8 (gate.readReg64 .x19 + 72#64 + BitVec.ofNat 64 i.val) =
        t.mem.read8 (gate.readReg64 .x20 + (n <<< 7) + BitVec.ofNat 64 i.val)) ∧
      (∀ p, r ≤ (p - (gate.readReg64 .x19 + 72#64)).toNat → out.mem.cells p = t.mem.cells p) := by
  obtain ⟨path, core, atTail, ready, image, ctx, src, _⟩ :=
    full_refill_direct_core opening descriptor refillPlace aligned nonempty stackAligned writable borrow
  have finish := tail_returns grants atTail image ready opening.live
  refine ⟨path.trans finish.path,
    finish.abi, core, ?_, ?_⟩
  · intro i
    have bytes := finish.bytes i
    rw [ctx, src] at bytes
    exact bytes
  · intro p outside
    apply finish.outside
    rwa [ctx]

theorem full_refill_short_tail_returns {base : Word} {s : Arm64.State} {refill r : Nat}
    (opening : Opening base s) (descriptor : DescriptorPlacement s)
    (refillPlace : FullRefillPlacement base (described s) refill)
    (aligned : (refillAlignedState s refill).readReg64 .x20 &&& 7#64 = 0#64)
    (short : (refillDirectGate s refill).readReg64 .x21 >>> 7 = 0#64)
    (grants : UpdateTailGrants s (refillDirectCall s refill) r) :
    let t := refillDirectCall s refill
    let out := updateReturned t r
    LinkedPath s out ∧ OrdinaryABI s out ∧
      (∀ i : Fin r, out.mem.read8 (t.readReg64 .x19 + 72#64 + BitVec.ofNat 64 i.val) =
        t.mem.read8 (t.readReg64 .x20 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, r ≤ (p - (t.readReg64 .x19 + 72#64)).toNat → out.mem.cells p = t.mem.cells p) := by
  let gate := refillDirectGate s refill
  let t := refillDirectCall s refill
  obtain ⟨before, gatePC, live, text⟩ := full_refill_direct_gate opening descriptor refillPlace aligned
  obtain ⟨⟨_, gatePath⟩, view, pc⟩ := routeBlocks gatePC live text
  rw [if_pos short] at pc
  have finish := tail_returns grants pc (gatePath.keepsCode text) (view.status.trans live) opening.live
  exact ⟨before.trans ((show LinkedPath gate t from ⟨_, gatePath⟩).trans finish.path), finish.abi, finish.bytes, finish.outside⟩

end Crypto.SHA512Update.ARM64
