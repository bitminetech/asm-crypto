import Proofs.SHA512Update.RISCV64Opening
import Proofs.SHA512Update.RISCV64Return
import Proofs.SHA512Blocks.RISCV64OrdinaryUpdateGate

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.SHA512Block.RISCV64 (ScopedSeedPhase SegmentAccess seedUpdateInput)
open Crypto.SHA512Blocks.RISCV64.Caller (skipBlocksImage skipBlocksCode skipBlocksChecked skipBlocksBound gateEffect
  UpdateTailPlacement tailStart tailEnd tailReturned)
open Crypto.SHA512OneShot.RISCV64 (tailCopySetup_effect)

def afterGate (s : CPU) := execute skipBlocksCode (described s)

theorem gate_from_fresh {scope : BorrowScope} {base : Addr} {s : CPU}
    (opening : Opening base s) (fresh : fill s = 0#64)
    (admit : SegmentAccess skipBlocksImage skipBlocksCode (described s) (afterGate s)) :
    let t := afterGate s
    ScopedSeedPhase scope s t ∧
      t.pc = base + (if messageCount s >>> 7 = 0#64 then 162#64 else 144#64) ∧
      t.reg 2#5 = s.reg 2#5 - 112#64 ∧ t.reg 8#5 = s.reg 10#5 ∧
      t.reg 9#5 = seedUpdateInput s ∧ t.reg 18#5 = messageCount s ∧
      t.reg 12#5 = messageCount s >>> 7 := by
  obtain ⟨front, inf⟩ := described_replays (scope := scope) opening
  have stage := ScopedSeedPhase.segment (scope := scope) admit skipBlocksChecked.1 skipBlocksChecked.2 skipBlocksBound
  obtain ⟨haveCount, length, context, source, stack, _, cursor⟩ := gateEffect (described s)
  refine ⟨front.trans stage, ?_, stack.trans inf.stack, context.trans inf.context,
    source.trans inf.source, length.trans inf.remaining,
    haveCount.trans (congrArg (fun w : Addr => w >>> (7 : Nat)) inf.remaining)⟩
  unfold afterGate
  rw [cursor, inf.remaining, inf.cursor, if_pos fresh, BitVec.add_assoc]
  split <;> rfl

private theorem short_mask (x : BitVec 64) (short : x >>> 7 = 0#64) : x &&& 127#64 = x := by
  have numeric := congrArg BitVec.toNat short
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at numeric
  change x.toNat / 128 = 0 at numeric
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem count_before_tail (x z : BitVec 64) (small : z < 8#64) :
    127#64 ≤ x + 64#64 + z - (x + 72#64) := by
  have cancel : x + 64#64 + z - (x + 72#64) = z - 8#64 := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    rw [BitVec.sub_eq_add_neg]
    calc
      _ = x + z + (72#64 + -8#64) := by
        rw [show 72#64 + -8#64 = 64#64 from rfl, BitVec.add_assoc x 64#64, BitVec.add_comm 64#64 z, ← BitVec.add_assoc]
      _ = _ := by ac_rfl
  rw [cancel, BitVec.le_def, BitVec.toNat_sub]
  have bound : z.toNat < 8 := small
  change 127 ≤ (2^64 - 8 + z.toNat) % 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem no_buffer_no_blocks {scope : BorrowScope} {base : Addr} {s : CPU}
    (opening : Opening base s) (fresh : fill s = 0#64) (short : messageCount s >>> 7 = 0#64)
    (gate : SegmentAccess skipBlocksImage skipBlocksCode (described s) (afterGate s))
    (plan : UpdateTailPlacement (afterGate s) (messageCount s).toNat)
    (apart : ∀ i < (messageCount s).toNat, (messageCount s).toNat ≤
      ((tailStart (afterGate s)).reg 9#5 + BitVec.ofNat 64 i - (tailStart (afterGate s)).reg 7#5).toNat)
    (stack : (tailEnd (afterGate s) (messageCount s).toNat).reg 2#5 = s.reg 2#5 - 112#64)
    (even : (s.reg 1#5).toNat % 2 = 0)
    (save : ∀ i : Fin 13, let t := tailEnd (afterGate s) (messageCount s).toNat
      t.mem.read64 (t.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register)
    (payload : ∀ i : Fin (messageCount s).toNat, let p := seedUpdateInput s + BitVec.ofNat 64 i.val
      104 ≤ (p - savedBase s).toNat ∧ 8 ≤ (p - (s.reg 10#5 + 64#64)).toNat) :
    let n := (messageCount s).toNat
    let out := tailReturned (afterGate s) n
    ScopedSeedPhase scope s out ∧ ReturnResult s (tailEnd (afterGate s) n) out ∧
      out.mem.read64 (s.reg 10#5 + 64#64) = oldCount s + messageCount s ∧
      (∀ i : Fin n, out.mem.read8 (s.reg 10#5 + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read8 (seedUpdateInput s + BitVec.ofNat 64 i.val)) ∧
      (∀ p, 104 ≤ (p - savedBase s).toNat → 8 ≤ (p - (s.reg 10#5 + 64#64)).toNat →
        n ≤ (p - (s.reg 10#5 + 72#64)).toNat → out.mem.cells p = s.mem.cells p) := by
  let n := (messageCount s).toNat
  let t := afterGate s
  obtain ⟨front, _, _, context, source, length, _⟩ := gate_from_fresh (scope := scope) opening fresh gate
  have size := congrArg BitVec.toNat short
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at size
  change n / 128 = 0 at size
  have fit : n ≤ 127 := by omega
  have args := tailCopySetup_effect t
  have count : (tailStart t).reg 6#5 = BitVec.ofNat 64 n := by
    rw [show (tailStart t).reg 6#5 = _ from args.bytes, length, short_mask _ short]
    exact (BitVec.ofNat_toNat 64 (messageCount s)).symm
  obtain ⟨suffix, abi, copied, preserved⟩ := tail_returns (scope := scope) plan fit count apart stack even save
  have gateMem : t.mem = (described s).mem := (gateEffect (described s)).2.2.2.2.2.1
  have fixed := (described_replays (scope := scope) opening).2
  have framing (p : Addr) (away : n ≤ (p - (s.reg 10#5 + 72#64)).toNat) :
      (tailReturned t n).mem.cells p = (described s).mem.cells p := by
    have bound : n ≤ (p - (t.reg 8#5 + 72#64)).toNat := by rw [context]; exact away
    exact (preserved p bound).trans (congrArg (fun m : Arm64.Memory => m.cells p) gateMem)
  refine ⟨front.trans suffix, abi, ?_, ?_, ?_⟩
  · rw [← fixed.total]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply framing
    apply Nat.le_trans fit
    have bound : BitVec.ofNat 64 i.val < 8#64 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      exact i.isLt
    exact count_before_tail _ _ bound
  · intro i
    have one := copied i
    rw [context, source, gateMem] at one
    have safe := payload i
    exact one.trans (Crypto.ARM64.Imported.read8_of_cell _ (described_cells opening _ safe.1 safe.2))
  · intro p stack count tail
    exact (framing p tail).trans (described_cells opening p stack count)

end Crypto.SHA512Update.RISCV64
