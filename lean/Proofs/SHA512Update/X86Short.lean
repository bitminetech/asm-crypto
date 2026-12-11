import Proofs.SHA512Update.X86Opening
import Proofs.SHA512Update.X86Return

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess RepairedUpdatePath skipRefill skipBlocks
  UpdateTailPlacement TailCopyInput tailCopyStart tailCopied tailReturned)
open Crypto.HMACSHA256.X86_64 (savedBase)

theorem block_gate_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 37#64) = true) :
    let out := run skipBlocks s
    let count := s.regs.get .r12 >>> 7
    out.rip = s.rip + (if count = 0#64 then 37#64 else 9#64) ∧ out.ms = none ∧
      out.regs = s.regs.set .rdx count ∧ out.mem = s.mem := by
  let mov : Instr := ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  let shift : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 7#8), 4⟩
  let moved := step mov s
  let shifted := step shift moved
  let count := s.regs.get .r12 >>> 7
  have move : moved = {s with regs := s.regs.set .rdx (s.regs.get .r12), rip := s.rip + 3#64} := by
    simp [moved, mov, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have shiftEffect : shifted.rip = s.rip + 7#64 ∧ shifted.ms = none ∧ shifted.flags.zf = decide (count = 0#64) ∧
      shifted.regs = s.regs.set .rdx count ∧ shifted.mem = s.mem := by
    simp (config := {decide := true}) [shifted, move, shift, step, Cpu.stopped, live, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
      Flags.shiftCount, Flags.fromResult, Value.isZero, Value.trunc_q, Value.writeView, Regs.get_set_same,
      BitVec.add_assoc, count]
    unfold Flags.shiftFlags
    simp [Flags.fromResult, Value.isZero, Value.trunc_q]
    by_cases zero : s.regs.get .r12 >>> 7 = 0#64 <;> simp [zero]
  change let out := step ⟨.jcc .e 28#64, 2⟩ shifted
    out.rip = _ ∧ out.ms = none ∧ out.regs = _ ∧ out.mem = _
  rw [step_jcc _ _ shiftEffect.2.1 (fun _ => by rw [shiftEffect.1]; simpa only [BitVec.add_assoc] using target)]
  by_cases zero : count = 0#64 <;>
    simp [Cc.eval, shiftEffect.1, shiftEffect.2.1, shiftEffect.2.2.1, shiftEffect.2.2.2.1, shiftEffect.2.2.2.2,
      zero, BitVec.add_assoc, count] at *

def afterSkip (s : Cpu) := run skipRefill (described s)
def afterGate (s : Cpu) := run skipBlocks (afterSkip s)

structure FreshGate (base : Val) (rights : Authority) (s : Cpu) : Prop where
  opening : Opening base rights s
  empty : updateCountWord s &&& 127#64 = 0#64
  skip : RepairedUpdateAccess base rights (described s) skipRefill
  gate : RepairedUpdateAccess base rights (afterSkip s) skipBlocks
  skipTarget : canonical (base + 141#64) = true
  tailTarget : canonical (base + 178#64) = true

theorem gate_from_fresh {base rights s} (g : FreshGate base rights s) :
    let n := updateLengthWord s >>> 7
    let t := afterGate s
    RepairedUpdatePath base rights s t ∧
      t.rip = base + (if n = 0#64 then 178#64 else 150#64) ∧
      t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      t.regs.get .rbx = s.regs.get .rdi ∧ t.regs.get .rbp = s.regs.get .rsi + updateOffsetWord s ∧
      t.regs.get .r12 = updateLengthWord s ∧ t.regs.get .rdx = n ∧ t.mem = (described s).mem := by
  obtain ⟨front, args⟩ := described_replays g.opening
  have jump : canonical ((described s).rip + 94#64) = true := by
    rw [args.pc, BitVec.add_assoc]
    exact g.skipTarget
  obtain ⟨position, live, regs, ram⟩ := refill_branch (described s) args.live jump
  have skipped : (afterSkip s).rip = base + 141#64 := by
    unfold afterSkip
    rw [position, args.count, if_pos g.empty, args.pc, BitVec.add_assoc]
    rfl
  have target : canonical ((afterSkip s).rip + 37#64) = true := by
    rw [skipped, BitVec.add_assoc]
    exact g.tailTarget
  have remains : (afterSkip s).regs.get .r12 = updateLengthWord s := by
    unfold afterSkip
    rw [regs, args.length]
  have view := block_gate_effect (afterSkip s) live target
  have r : (afterGate s).regs = (described s).regs.set .rdx (updateLengthWord s >>> 7) := by
    unfold afterGate
    rw [view.2.2.1, remains]
    exact congrArg (fun p : Regs => p.set .rdx (updateLengthWord s >>> 7)) regs
  have keep (x : GPR) (ne : .rdx ≠ x) :
      (afterGate s).regs.get x = (described s).regs.get x := by
    rw [r]
    exact Regs.get_set_ne _ _ _ _ ne
  refine ⟨front.trans ((MachineSeedPath.fragment g.skip).trans (MachineSeedPath.fragment g.gate)),
    ?_, view.2.1, (keep .rsp (by decide)).trans args.stack, (keep .rbx (by decide)).trans args.context,
    (keep .rbp (by decide)).trans args.source, (keep .r12 (by decide)).trans args.length,
    r ▸ Regs.get_set_same _ _ _, view.2.2.2.trans ram⟩
  unfold afterGate
  rw [view.1, remains, skipped, BitVec.add_assoc]
  split <;> rfl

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

theorem no_buffer_no_blocks {base rights s} (gate : FreshGate base rights s)
    (short : updateLengthWord s >>> 7 = 0#64)
    (plan : UpdateTailPlacement base rights (afterGate s) (updateLengthWord s).toNat)
    (input : TailCopyInput (tailCopyStart (afterGate s)) (updateLengthWord s).toNat)
    (restored : ReturnPlacement base rights s (tailCopied (afterGate s) (updateLengthWord s).toNat))
    (payload : ∀ i : Fin (updateLengthWord s).toNat,
      let p := s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 i.val
      48 ≤ (p - savedBase s).toNat ∧ 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat) :
    let n := (updateLengthWord s).toNat
    let out := tailReturned (afterGate s) n
    RepairedUpdatePath base rights s out ∧ ReturnResult s (tailCopied (afterGate s) n) out ∧
      (afterGate s).rip = base + 178#64 ∧
      out.mem.readSize .q (s.regs.get .rdi + 64#64) = updateCountWord s + updateLengthWord s ∧
      (∀ i : Fin n, out.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read (s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 i.val)) ∧
      (∀ p, 48 ≤ (p - savedBase s).toNat → 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat →
        n ≤ (p - (s.regs.get .rdi + 72#64)).toNat → out.mem.read p = s.mem.read p) := by
  let n := (updateLengthWord s).toNat
  let t := afterGate s
  obtain ⟨front, site, live, _, context, source, _, _, ram⟩ := gate_from_fresh gate
  have tailPC : t.rip = base + 178#64 := site.trans (congrArg (base + ·) (if_pos short))
  obtain ⟨tail, abi, copied, preserved⟩ := tail_returns plan live input restored
  have framing (p : Val) (away : n ≤ (p - (s.regs.get .rdi + 72#64)).toNat) :
      (tailReturned t n).mem.read p = (described s).mem.read p := by
    have bound : n ≤ (p - (t.regs.get .rbx + 72#64)).toNat := by rw [context]; exact away
    exact (preserved p bound).trans (congrArg (fun m : Mem => m.read p) ram)
  refine ⟨front.trans tail, abi, tailPC, ?_, ?_, ?_⟩
  · have total := (described_replays gate.opening).2.memory
    have tmp : (described s).mem.readSize .q (s.regs.get .rdi + 64#64) =
        updateCountWord s + updateLengthWord s := by
      rw [total, Crypto.X86_64.read64_write64]
    rw [← tmp]
    apply read_qword
    intro i
    apply framing
    apply Nat.le_trans (Nat.le_of_lt_succ input.bounded)
    have bound : BitVec.ofNat 64 i.val < 8#64 := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      exact i.isLt
    exact count_before_tail _ _ bound
  · intro i
    have one := copied i
    rw [context, source, ram] at one
    have safe := payload i
    exact one.trans (described_bytes gate.opening _ safe.1 safe.2)
  · intro p save count tail
    exact (framing p tail).trans (described_bytes gate.opening p save count)

end Crypto.SHA512Update.X86_64
