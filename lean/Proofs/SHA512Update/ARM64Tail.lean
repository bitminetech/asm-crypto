import Proofs.SHA512Update.ARM64Control

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Blocks.ARM64.Caller
  (OrdinaryABI UpdateTailGrants updateCopied updateReady updateReturned updateTail_replays linkLocal)
open Crypto.SHA512OneShot.ARM64 (copyBuffer_data tailArguments_effect)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay LinkedPath)
open Crypto.SHA512Block.ARM64 (updateTailArgsCode)
open Crypto.ARM64.Imported (runDecoded)

structure TailResult (entry tail out : Arm64.State) (n : Nat) : Prop where
  path : LinkedPath tail out
  abi : OrdinaryABI entry out
  bytes : ∀ i : Fin n, out.mem.read8 (tail.readReg64 .x19 + 72#64 + BitVec.ofNat 64 i.val) =
    tail.mem.read8 (tail.readReg64 .x20 + BitVec.ofNat 64 i.val)
  outside : ∀ p, n ≤ (p - (tail.readReg64 .x19 + 72#64)).toNat → out.mem.cells p = tail.mem.cells p

theorem tail_returns {base : Word} {entry tail : Arm64.State} {n : Nat}
    (grants : UpdateTailGrants entry tail n) (pc : tail.pc = base + 180#64)
    (text : (program base).CodeLoaded tail.mem) (live : tail.status = .Running)
    (entryLive : entry.status = .Running) : TailResult entry tail (updateReturned tail n) n := by
  obtain ⟨replay, frame⟩ := updateTail_replays entry tail n grants pc text live entryLive
  obtain ⟨_, events, run, safe⟩ := replay
  have prep := tailArguments_effect tail
  have move := copyBuffer_data (runDecoded updateTailArgsCode tail) n grants.copy
  have memory : (updateReturned tail n).mem = (updateCopied tail n).mem := frame.memory
  have status : (updateReturned tail n).readReg64 .x0 = 0#64 := by
    have fixed := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
      (Crypto.HMACSHA256.ARM64.restoreCode 112#64) (updateReady tail n) (by decide +kernel)
    exact (fixed.regs 0#5 (by decide)).trans (show (updateReady tail n).readReg64 .x0 = 0#64 from rfl)
  refine ⟨⟨events, LinkedReplay.from run (linkLocal safe)⟩,
    ⟨frame.stack, frame.returns, frame.registers, status, frame.status.trans entryLive⟩, ?_, ?_⟩
  · intro i
    have src := move.2.1 i
    rw [prep.target, prep.source, prep.memory] at src
    rw [memory]
    exact src
  · intro p away
    have untouched := move.2.2 p
    rw [prep.target, prep.memory] at untouched
    rw [memory]
    exact untouched away

def tailOnly (s : Arm64.State) := runDecoded blockGate (described s)

theorem no_buffer_no_blocks {base : Word} {entry : Arm64.State} {n : Nat}
    (opening : Opening base entry) (descriptor : DescriptorPlacement entry)
    (empty : fill entry = 0#64) (short : messageCount entry >>> 7 = 0#64)
    (grants : UpdateTailGrants entry (tailOnly entry) n) :
    let out := updateReturned (tailOnly entry) n
    LinkedPath entry out ∧ OrdinaryABI entry out ∧
      (∀ i : Fin n, out.mem.read8 (entry.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
        (described entry).mem.read8 (messageStart entry + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (entry.readReg64 .x0 + 72#64)).toNat →
        out.mem.cells p = (described entry).mem.cells p) := by
  let s := described entry
  have pre := described_replays opening descriptor
  have start : s.pc = base + 148#64 := by rw [pre.cursor, if_pos empty]
  obtain ⟨⟨_, step⟩, view, site⟩ := routeBlocks start pre.live pre.text
  rw [pre.remaining, if_pos short] at site
  have post := tail_returns grants site (step.keepsCode pre.text) (view.status.trans pre.live) opening.live
  have ctx : (tailOnly entry).readReg64 .x19 = entry.readReg64 .x0 := view.context.trans pre.context
  have source : (tailOnly entry).readReg64 .x20 = messageStart entry := view.source.trans pre.source
  refine ⟨pre.path.trans ((show LinkedPath s (tailOnly entry) from ⟨_, step⟩).trans post.path),
    post.abi, ?_, ?_⟩
  · intro i
    have bytes := post.bytes i
    change _ = (runDecoded blockGate s).mem.read8 _ at bytes
    rw [ctx, source, view.memory] at bytes
    exact bytes
  · intro p outside
    have unchanged := post.outside p
    change _ → _ = (runDecoded blockGate s).mem.cells p at unchanged
    rw [ctx, view.memory] at unchanged
    exact unchanged outside

private theorem mask_short (x : BitVec 64) (small : x >>> 7 = 0#64) : x &&& 127#64 = x := by
  have numeric := congrArg BitVec.toNat small
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at numeric
  change x.toNat / 128 = 0 at numeric
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem count_before_tail (y z : BitVec 64) (small : z < 8#64) :
    127#64 ≤ y + 64#64 + z - (y + 72#64) := by
  have cancel : y + 64#64 + z - (y + 72#64) = z - 8#64 := by
    calc
      _ = (y + 72#64) + (z - 8#64) - (y + 72#64) := by
        congr 1
        rw [BitVec.sub_eq_add_neg]
        calc
          _ = y + z + (72#64 + -8#64) := by
            rw [show 72#64 + -8#64 = 64#64 from rfl, BitVec.add_assoc y 64#64, BitVec.add_comm 64#64 z, ← BitVec.add_assoc]
          _ = _ := by ac_rfl
      _ = _ := by
        rw [BitVec.add_comm (y + 72#64), BitVec.add_sub_cancel]
  rw [cancel, BitVec.le_def, BitVec.toNat_sub]
  have zBound : z.toNat < 8 := small
  change 127 ≤ (2^64 - 8 + z.toNat) % 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem no_buffer_no_blocks_original {base : Word} {entry : Arm64.State} {n : Nat}
    (opening : Opening base entry) (descriptor : DescriptorPlacement entry)
    (empty : fill entry = 0#64) (short : messageCount entry >>> 7 = 0#64)
    (grants : UpdateTailGrants entry (tailOnly entry) n)
    (payload : ∀ i : Fin n, let p := messageStart entry + BitVec.ofNat 64 i.val
      ¬ (saveArea entry).Contains p ∧ 8 ≤ (p - (entry.readReg64 .x0 + 64#64)).toNat) :
    let out := updateReturned (tailOnly entry) n
    LinkedPath entry out ∧ OrdinaryABI entry out ∧ n = (messageCount entry).toNat ∧
      out.mem.read64 (entry.readReg64 .x0 + 64#64) = oldCount entry + messageCount entry ∧
      (∀ i : Fin n, out.mem.read8 (entry.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
        entry.mem.read8 (messageStart entry + BitVec.ofNat 64 i.val)) ∧
      (∀ p, ¬ (saveArea entry).Contains p →
        8 ≤ (p - (entry.readReg64 .x0 + 64#64)).toNat →
        n ≤ (p - (entry.readReg64 .x0 + 72#64)).toNat → out.mem.cells p = entry.mem.cells p) := by
  obtain ⟨path, abi, bytes, outside⟩ := no_buffer_no_blocks opening descriptor empty short grants
  have front := described_replays opening descriptor
  have wordCount : BitVec.ofNat 64 n = messageCount entry := by
    have c := grants.copy.count
    have args := tailArguments_effect (tailOnly entry)
    have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (described entry) 28#64
    have left : (tailOnly entry).readReg64 .x21 = messageCount entry := gate.length.trans front.remaining
    rw [args.count, left] at c
    exact c.symm.trans (mask_short _ short)
  have length : n = (messageCount entry).toNat := by
    have q := congrArg BitVec.toNat wordCount
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := grants.copy.fits; omega)] at q
    exact q
  refine ⟨path, abi, length, ?_, ?_, ?_⟩
  · rw [← front.total]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply outside
    have delta (x : Word) (j : Fin 8) :
        127 ≤ (x + 64#64 + BitVec.ofNat 64 j.val - (x + 72#64)).toNat := by
      have bound : (BitVec.ofNat 64 j.val) < 8#64 := by
        rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
        exact j.isLt
      exact count_before_tail x _ bound
    exact Nat.le_trans grants.copy.fits (delta _ i)
  · intro i
    have rights := payload i
    exact (bytes i).trans (Crypto.ARM64.Imported.read8_of_cell _ (described_cells opening _ rights.1 rights.2))
  · intro p save count tail
    exact (outside p tail).trans (described_cells opening p save count)

end Crypto.SHA512Update.ARM64
