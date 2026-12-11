import Proofs.SHA512Update.ARM64ShortRefill

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.SHA512OneShot.ARM64 (CopyGrants copyBuffer copyPrefix copyPrefix_effect copyBuffer_data)
open Crypto.SHA512Block.ARM64 (seedCopyTest seedCopyByte seedCopyTest_effect)

private def heldCopy (r : Nat) : Bool := r == 21 || r == 22

private theorem copyPrefix_keeps (s : Arm64.State) (n : Nat) (r : BitVec 5) (h : heldCopy r.toNat = true) :
    (copyPrefix s n).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have guard := (decoded_register_frame heldCopy seedCopyTest (copyPrefix s i) (by decide +kernel)).regs r h
    have write := (decoded_register_frame heldCopy seedCopyByte (runDecoded seedCopyTest (copyPrefix s i))
      (by decide +kernel)).regs r h
    exact write.trans (guard.trans ih)

structure RefillView (s t : Arm64.State) (n : Nat) : Prop where
  size : copyAmount s = BitVec.ofNat 64 n
  context : t.readReg64 .x19 = s.readReg64 .x19
  source : t.readReg64 .x20 = s.readReg64 .x20 + BitVec.ofNat 64 n
  remaining : t.readReg64 .x21 = s.readReg64 .x21 - BitVec.ofNat 64 n
  filled : t.readReg64 .x22 = s.readReg64 .x22 + BitVec.ofNat 64 n
  stack : t.sp = s.sp
  status : t.status = s.status
  bytes : ∀ j : Fin n, t.mem.read8 ((s.readReg64 .x19 + 72#64 + s.readReg64 .x22) + BitVec.ofNat 64 j.val) =
    s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 j.val)
  outside : ∀ p, n ≤ (p - (s.readReg64 .x19 + 72#64 + s.readReg64 .x22)).toNat →
    t.mem.cells p = s.mem.cells p

theorem refill_view (s : Arm64.State) (n : Nat) (g : CopyGrants (refillStarted s) n) :
    RefillView s (refillRouted s n) n := by
  let begin := refillStarted s
  let mid := copyPrefix begin n
  let copied := refillCopied s n
  let out := refillRouted s n
  have args := refill_effect s
  have body := copyPrefix_effect begin n g n (Nat.le_refl n)
  have zero := seedCopyTest_effect mid
  have gate := refill_gate_effect copied
  have regs (r : Arm64.Reg) : out.readReg64 r = mid.readReg64 r := by
    unfold Arm64.State.readReg64
    rw [show out.regs = copied.regs from gate.2.1, show copied.regs = mid.regs from zero.regs,
      show out.sp = copied.sp from gate.2.2.1, show copied.sp = mid.sp from zero.stack]
  have amount : copyAmount s = BitVec.ofNat 64 n := args.copy.symm.trans g.count
  have ctl (r : BitVec 5) (h : heldCopy r.toNat = true) : out.readReg64 (.gpr r) = begin.readReg64 (.gpr r) :=
    (regs (.gpr r)).trans (copyPrefix_keeps begin n r h)
  have ram : out.mem = copied.mem := gate.2.2.2.1
  have data := copyBuffer_data begin n g
  refine ⟨amount, (regs .x19).trans (body.context.trans args.context),
    (regs .x20).trans (body.source.trans (congrArg (· + BitVec.ofNat 64 n) args.source)),
    (ctl 21#5 (by decide)).trans (args.remaining.trans (congrArg (s.readReg64 .x21 - ·) amount)),
    (ctl 22#5 (by decide)).trans (args.filled.trans (congrArg (s.readReg64 .x22 + ·) amount)),
    gate.2.2.1.trans (zero.stack.trans (body.stack.trans args.stack)),
    gate.2.2.2.2.trans (zero.status.trans (body.status.trans args.status)), ?_, ?_⟩
  · intro j
    have moved := data.2.1 j
    rw [show begin.readReg64 .x11 = _ from args.dest, show begin.readReg64 .x20 = _ from args.source,
      show begin.mem = _ from args.memory] at moved
    exact (congrArg (fun m : Arm64.Memory => m.read8 _) ram).trans moved
  · intro p outside
    have keep := data.2.2 p
    rw [show begin.readReg64 .x11 = _ from args.dest, show begin.mem = _ from args.memory] at keep
    exact (congrArg (fun m : Arm64.Memory => m.cells p) ram).trans (keep outside)

open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)

theorem partial_refill_returns {base : Word} {entry : Arm64.State}
    (opening : Opening base entry) (descriptor : DescriptorPlacement entry)
    (active : fill entry ≠ 0#64)
    (short : (fill entry).toNat + (messageCount entry).toNat < 128)
    (copy : CopyGrants (refillStarted (described entry)) (messageCount entry).toNat)
    (saved : ReturnPlacement entry (refillRouted (described entry) (messageCount entry).toNat)) :
    let n := (messageCount entry).toNat
    let front := described entry
    let out := finish (refillRouted front n)
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      (∀ i : Fin n, out.mem.read8 (entry.readReg64 .x0 + 72#64 + fill entry + BitVec.ofNat 64 i.val) =
        front.mem.read8 (messageStart entry + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (entry.readReg64 .x0 + 72#64 + fill entry)).toNat →
        out.mem.cells p = front.mem.cells p) := by
  let n := (messageCount entry).toNat
  let front := described entry
  let final := refillRouted front n
  have begin := described_replays opening descriptor
  have view := refill_view front n copy
  have reached : front.pc = base + 64#64 := begin.cursor.trans (congrArg (base + ·) (if_neg active))
  have after : final.readReg64 .x22 = fill entry + messageCount entry := by
    rw [show final.readReg64 .x22 = _ from view.filled, begin.fillCount,
      show BitVec.ofNat 64 n = messageCount entry from BitVec.ofNat_toNat 64 _]
  have valid : (final.readReg64 .x22).toNat < 128 := by
    rw [after, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact short
  have gate := refill_gate_effect (refillCopied front n)
  have filled : final.readReg64 .x22 = (refillCopied front n).readReg64 .x22 := by
    unfold Arm64.State.readReg64
    rw [show final.regs = _ from gate.2.1, show final.sp = _ from gate.2.2.1]
  have place : ShortRefillPlacement base entry front n :=
    ⟨reached, begin.live, begin.text, copy, filled ▸ valid, saved⟩
  obtain ⟨path, abi, memory⟩ := short_refill_returns place opening.live
  have outmem : (finish final).mem = final.mem := memory.trans gate.2.2.2.1.symm
  refine ⟨begin.path.trans path, abi, ?_, ?_⟩
  · intro i
    have wrote := view.bytes i
    rw [begin.context, begin.fillCount, begin.source] at wrote
    exact (congrArg (fun m : Arm64.Memory => m.read8 _) outmem).trans wrote
  · intro p away
    have keeps := view.outside p
    rw [begin.context, begin.fillCount] at keeps
    exact (congrArg (fun m : Arm64.Memory => m.cells p) outmem).trans (keeps away)

end Crypto.SHA512Update.ARM64
