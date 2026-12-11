import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86FullRefillUnaligned

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Blocks.X86_64 (snapshot returned CompressorResult argumentBlocks)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess updateFetch tailCopyStart tailCopied tailReturned UpdateTailPlacement TailCopyInput skipRefill skipBlocks)

abbrev refillBlockStart (s : Cpu) (refill : Nat) := refillAligned (refillStart s) refill
abbrev refillBlockGate (s : Cpu) (refill : Nat) := run skipBlocks (refillBlockStart s refill)

private theorem full_refill_block_gate {root rights entry refill}
    (opening : Opening (root + 176#64) rights entry)
    (branch : RepairedUpdateAccess (root + 176#64) rights (described entry) skipRefill)
    (plan : FullRefill root rights (refillStart entry) refill)
    (gate : RepairedUpdateAccess (root + 176#64) rights (refillBlockStart entry refill) skipBlocks)
    (aligned : ((refillStart entry).regs.get .rbp + BitVec.ofNat 64 refill) &&& 7#64 = 0#64)
    (canonicalTail : canonical (root + 176#64 + 178#64) = true) :
    let s := refillBlockStart entry refill
    let t := refillBlockGate entry refill
    let n := s.regs.get .r12 >>> 7
    UpdatePath root rights entry t ∧ t.ms = none ∧ t.regs.get .rdx = n ∧
      t.rip = root + 176#64 + (if n = 0#64 then 178#64 else 150#64) := by
  let s := refillBlockStart entry refill
  let t := refillBlockGate entry refill
  obtain ⟨first, _⟩ := described_replays opening
  obtain ⟨_, front⟩ := update_linked first
  obtain ⟨_, branchPath, _, _⟩ := matchedFragment (updateFetch root) branch branch rfl
  obtain ⟨_, rf, _, _, _, _⟩ := full_refill_matched plan plan rfl rfl rfl rfl
  obtain ⟨view, pc⟩ := full_refill_route_effect plan
  rw [if_pos aligned] at pc
  have tailPC : canonical (s.rip + 37#64) = true := by
    change canonical ((refillAligned (refillStart entry) refill).rip + 37#64) = true
    rw [pc, BitVec.add_assoc]
    exact canonicalTail
  have h := block_gate_effect s view.live tailPC
  obtain ⟨_, atGate, _, _⟩ := matchedFragment (updateFetch root) gate gate rfl
  refine ⟨⟨_, front.append (branchPath.append (rf.append atGate))⟩, h.2.1, ?_, ?_⟩
  · change (run skipBlocks s).regs.get .rdx = _
    rw [h.2.2.1, Regs.get_set_same]
  · change (run skipBlocks s).rip = _
    rw [h.1, pc, BitVec.add_assoc]
    split <;> rfl

theorem full_refill_direct_returns {root rights entry refill residual}
    (opening : Opening (root + 176#64) rights entry)
    (branch : RepairedUpdateAccess (root + 176#64) rights (described entry) skipRefill)
    (plan : FullRefill root rights (refillStart entry) refill)
    (gate : RepairedUpdateAccess (root + 176#64) rights (refillBlockStart entry refill) skipBlocks)
    (aligned : ((refillStart entry).regs.get .rbp + BitVec.ofNat 64 refill) &&& 7#64 = 0#64)
    (canonicalTail : canonical (root + 176#64 + 178#64) = true)
    (nonempty : ((refillBlockStart entry refill).regs.get .r12 >>> 7) ≠ 0#64)
    (dispatch : DirectPlacement root rights (refillBlockGate entry refill))
    (tail : let n := (refillBlockStart entry refill).regs.get .r12 >>> 7
      UpdateTailPlacement (root + 176#64) rights (returned n.toNat (directTarget (refillBlockGate entry refill))) residual)
    (input : let n := (refillBlockStart entry refill).regs.get .r12 >>> 7
      TailCopyInput (tailCopyStart (returned n.toNat (directTarget (refillBlockGate entry refill)))) residual)
    (restore : let n := (refillBlockStart entry refill).regs.get .r12 >>> 7
      ReturnPlacement (root + 176#64) rights entry
        (tailCopied (returned n.toNat (directTarget (refillBlockGate entry refill))) residual)) :
    let n := (refillBlockStart entry refill).regs.get .r12 >>> 7
    let c := directTarget (refillBlockGate entry refill)
    let t := returned n.toNat c
    let out := tailReturned t residual
    UpdatePath root rights entry out ∧ ReturnResult entry (tailCopied t residual) out ∧
      CompressorResult c t (argumentBlocks (snapshot c n)) ∧
      (∀ i : Fin residual, out.mem.read (t.regs.get .rbx + 72#64 + BitVec.ofNat 64 i.val) =
        t.mem.read (t.regs.get .rbp + BitVec.ofNat 64 i.val)) ∧
      (∀ p, residual ≤ (p - (t.regs.get .rbx + 72#64)).toNat → out.mem.read p = t.mem.read p) := by
  let s := refillBlockGate entry refill
  let c := directTarget s
  let n := (refillBlockStart entry refill).regs.get .r12 >>> 7
  let t := returned n.toNat c
  obtain ⟨before, live, count, pc⟩ := full_refill_block_gate opening branch plan gate aligned canonicalTail
  change s.regs.get .rdx = n at count
  rw [if_neg nonempty] at pc
  have place : DirectPlacement root rights s :=
    ⟨pc, live, dispatch.buffers, dispatch.args, dispatch.call, dispatch.core, dispatch.flow⟩
  obtain ⟨_, compress, _, _⟩ := direct_compression_matched place place rfl rfl rfl rfl
  have ran : UpdatePath root rights s t := by
    change UpdatePath root rights s (returned n.toNat c)
    rw [← count]
    exact ⟨_, compress⟩
  have core : CompressorResult c t (argumentBlocks (snapshot c n)) := by
    change CompressorResult c (returned n.toNat c) (argumentBlocks (snapshot c n))
    rw [← count]
    exact place.core.result
  obtain ⟨suffix, abi, bytes, outside⟩ := tail_returns tail core.live input restore
  exact ⟨before.trans (ran.trans (update_linked suffix)), abi, core, bytes, outside⟩

theorem full_refill_short_tail_returns {root rights entry refill residual}
    (opening : Opening (root + 176#64) rights entry)
    (branch : RepairedUpdateAccess (root + 176#64) rights (described entry) skipRefill)
    (plan : FullRefill root rights (refillStart entry) refill)
    (gate : RepairedUpdateAccess (root + 176#64) rights (refillBlockStart entry refill) skipBlocks)
    (aligned : ((refillStart entry).regs.get .rbp + BitVec.ofNat 64 refill) &&& 7#64 = 0#64)
    (canonicalTail : canonical (root + 176#64 + 178#64) = true)
    (short : ((refillBlockStart entry refill).regs.get .r12 >>> 7) = 0#64)
    (tail : UpdateTailPlacement (root + 176#64) rights (refillBlockGate entry refill) residual)
    (input : TailCopyInput (tailCopyStart (refillBlockGate entry refill)) residual)
    (restore : ReturnPlacement (root + 176#64) rights entry (tailCopied (refillBlockGate entry refill) residual)) :
    let t := refillBlockGate entry refill
    let out := tailReturned t residual
    t.rip = root + 176#64 + 178#64 ∧ UpdatePath root rights entry out ∧ ReturnResult entry (tailCopied t residual) out ∧
      (∀ i : Fin residual, out.mem.read (t.regs.get .rbx + 72#64 + BitVec.ofNat 64 i.val) =
        t.mem.read (t.regs.get .rbp + BitVec.ofNat 64 i.val)) ∧
      (∀ p, residual ≤ (p - (t.regs.get .rbx + 72#64)).toNat → out.mem.read p = t.mem.read p) := by
  obtain ⟨before, live, _, pc⟩ := full_refill_block_gate opening branch plan gate aligned canonicalTail
  rw [if_pos short] at pc
  obtain ⟨suffix, abi, bytes, outside⟩ := tail_returns tail live input restore
  exact ⟨pc, before.trans (update_linked suffix), abi, bytes, outside⟩

end Crypto.SHA512Update.X86_64
