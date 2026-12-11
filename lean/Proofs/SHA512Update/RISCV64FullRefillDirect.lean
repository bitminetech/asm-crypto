import Proofs.SHA512Update.RISCV64FullRefillUnaligned
import Proofs.SHA512Update.RISCV64FreshDirect

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute PublicFlow)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess ScopedPolyPhase wordOffset)
open Crypto.SHA512Blocks.RISCV64 (Subcall snapshot returned)
open Crypto.SHA512Blocks.RISCV64.Caller
  (skipBlocksCode skipBlocksImage skipBlocksChecked skipBlocksBound gateEffect
    UpdateTailPlacement tailStart tailEnd tailReturned)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace BorrowedPhase)
open Crypto.Reference.SHA512Blocks (readState sha512Blocks)

abbrev refillGateStart (entry : CPU) (n : Nat) := refillAligned (described entry) n
abbrev refillBlockGate (entry : CPU) (n : Nat) := execute skipBlocksCode (refillGateStart entry n)

private theorem full_refill_block_gate {base : Addr} {scope : BorrowScope} {entry : CPU} {refill : Nat}
    (opening : Opening base entry) (rights : ScopedPermissions scope entry.mem)
    (plan : FullRefill base (described entry) refill)
    (aligned : ((described entry).reg 9#5 + BitVec.ofNat 64 refill) &&& 7#64 = 0#64)
    (gate : SegmentAccess skipBlocksImage skipBlocksCode
      (refillGateStart entry refill) (refillBlockGate entry refill)) :
    let s := refillGateStart entry refill
    let t := refillBlockGate entry refill
    let n := s.reg 18#5 >>> 7
    BorrowedPhase scope.protected entry t ∧ ScopedPermissions scope t.mem ∧
      t.reg 12#5 = n ∧ t.pc = base + (if n = 0#64 then 162#64 else 144#64) := by
  let s := refillGateStart entry refill
  let t := refillBlockGate entry refill
  obtain ⟨first, _⟩ := described_replays (scope := scope) opening
  obtain ⟨_, pre⟩ := first rights
  have front := BorrowedSailTrace.fromPoly pre
  have ready := rights.preserved front.permissions
  have same : PublicFlow refillKnown (described entry) (described entry) := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_, refillPath, _⟩ := full_refill_matched plan plan ready ready same
  have leading := front.append refillPath
  have admitted := ScopedPolyPhase.segment (scope := scope) gate
    skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound
  obtain ⟨_, poly⟩ := admitted (rights.preserved leading.permissions)
  have before := leading.append (BorrowedSailTrace.fromPoly poly)
  obtain ⟨_, site⟩ := full_refill_route plan
  rw [if_pos aligned] at site
  obtain ⟨count, _, _, _, _, _, pc⟩ := gateEffect s
  refine ⟨⟨_, before⟩, rights.preserved before.permissions, count, ?_⟩
  change (execute skipBlocksCode s).pc = _
  change s.pc = base + 138#64 at site
  rw [pc, site, BitVec.add_assoc]
  split <;> rfl

structure AlignedTail (entry tail : CPU) (n : Nat) : Prop where
  plan : UpdateTailPlacement tail n
  fit : n ≤ 127
  amount : (tailStart tail).reg 6#5 = BitVec.ofNat 64 n
  apart : ∀ i < n, let start := tailStart tail
    n ≤ (start.reg 9#5 + BitVec.ofNat 64 i - start.reg 7#5).toNat
  restore : ReturnPlacement entry (tailEnd tail n)

theorem full_refill_direct_returns {base : Addr} {scope : BorrowScope} {entry : CPU} {refill residual : Nat}
    (opening : Opening base entry) (rights : ScopedPermissions scope entry.mem)
    (plan : FullRefill base (described entry) refill)
    (aligned : ((described entry).reg 9#5 + BitVec.ofNat 64 refill) &&& 7#64 = 0#64)
    (gate : SegmentAccess skipBlocksImage skipBlocksCode
      (refillGateStart entry refill) (refillBlockGate entry refill))
    (nonempty : (refillGateStart entry refill).reg 18#5 >>> 7 ≠ 0#64)
    (dispatch : DirectPlacement (refillBlockGate entry refill))
    (close : let n := (refillGateStart entry refill).reg 18#5 >>> 7
      AlignedTail entry (returned (directTarget (refillBlockGate entry refill)) n.toNat) residual) :
    let n := (refillGateStart entry refill).reg 18#5 >>> 7
    let c := directTarget (refillBlockGate entry refill)
    let t := returned c n.toNat
    let out := tailReturned t residual
    BorrowedPhase scope.protected entry out ∧ ReturnResult entry (tailEnd t residual) out ∧
      t.pc = base + 162#64 ∧
      (∀ i : Fin 8, t.mem.read64 (c.reg 10#5 + wordOffset i.val) =
        (sha512Blocks (readState (snapshot c n).state) (snapshot c n).data.toArray n.toNat).2.words.get i) ∧
      (∀ i : Fin residual, out.mem.read8 (t.reg 8#5 + 72#64 + BitVec.ofNat 64 i.val) =
        t.mem.read8 (t.reg 9#5 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, residual ≤ (p - (t.reg 8#5 + 72#64)).toNat → out.mem.cells p = t.mem.cells p) := by
  let s := refillBlockGate entry refill
  let c := directTarget s
  let n := (refillGateStart entry refill).reg 18#5 >>> 7
  let t := returned c n.toNat
  obtain ⟨⟨_, before⟩, permitted, count, pc⟩ := full_refill_block_gate opening rights plan aligned gate
  rw [if_neg nonempty] at pc
  have args := direct_entry pc
  obtain ⟨ev, native, _, _⟩ := direct_compression_matched dispatch dispatch permitted permitted ⟨rfl, fun _ _ => rfl⟩
  have size : s.reg 12#5 = n := count
  have trace : BorrowedSailTrace scope.protected s ev t :=
    (congrArg (fun q : Addr => BorrowedSailTrace scope.protected s ev (returned c q.toNat)) size).mp native
  have core : Subcall c n := size ▸ dispatch.core
  obtain ⟨finish, abi, bytes, outside⟩ := tail_returns (scope := scope) close.plan close.fit
    close.amount close.apart close.restore.stack close.restore.even close.restore.words
  obtain ⟨_, rear⟩ := finish (permitted.preserved trace.permissions)
  exact ⟨⟨_, (before.append trace).append (BorrowedSailTrace.fromPoly rear)⟩, abi,
    core.abi.pc.trans args.ret, fun i => (core.reference i).2, bytes, outside⟩

theorem full_refill_short_tail_returns {base : Addr} {scope : BorrowScope} {entry : CPU} {refill residual : Nat}
    (opening : Opening base entry) (rights : ScopedPermissions scope entry.mem)
    (plan : FullRefill base (described entry) refill)
    (aligned : ((described entry).reg 9#5 + BitVec.ofNat 64 refill) &&& 7#64 = 0#64)
    (gate : SegmentAccess skipBlocksImage skipBlocksCode
      (refillGateStart entry refill) (refillBlockGate entry refill))
    (short : (refillGateStart entry refill).reg 18#5 >>> 7 = 0#64)
    (close : AlignedTail entry (refillBlockGate entry refill) residual) :
    let t := refillBlockGate entry refill
    let out := tailReturned t residual
    BorrowedPhase scope.protected entry out ∧ ReturnResult entry (tailEnd t residual) out ∧
      t.pc = base + 162#64 ∧
      (∀ i : Fin residual, out.mem.read8 (t.reg 8#5 + 72#64 + BitVec.ofNat 64 i.val) =
        t.mem.read8 (t.reg 9#5 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, residual ≤ (p - (t.reg 8#5 + 72#64)).toNat → out.mem.cells p = t.mem.cells p) := by
  obtain ⟨⟨_, before⟩, permitted, _, pc⟩ := full_refill_block_gate opening rights plan aligned gate
  rw [if_pos short] at pc
  obtain ⟨finish, abi, bytes, outside⟩ := tail_returns (scope := scope) close.plan close.fit
    close.amount close.apart close.restore.stack close.restore.even close.restore.words
  obtain ⟨_, rear⟩ := finish permitted
  exact ⟨⟨_, before.append (BorrowedSailTrace.fromPoly rear)⟩, abi, pc, bytes, outside⟩

end Crypto.SHA512Update.RISCV64
