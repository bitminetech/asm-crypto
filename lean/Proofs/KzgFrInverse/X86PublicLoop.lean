import Proofs.KzgFrInverse.X86Loop
import Proofs.KzgFrInverse.X86ProductPublic

noncomputable section

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrPow (ExponentWords)
open EthLib.Cryptography.Bls (Fr)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X25519.Mul.X86_64 (publicEvents)

structure RoundPointers (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  exponent : s.regs.get .rbp = t.regs.get .rbp

theorem RoundResources.inspect {base : Val} {auth : Authority} {s : Cpu} {e : ExponentWords} (r : RoundResources base auth s e)
    (pc : s.rip = powerBase base + 0xa1#64) (i : Fin 256) (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (current : Fr) (value : (readLimbs s.mem (accumulator s)).value = encodeValue current) :
    let t := squared s
    let u := inspected s
    RoundResources base auth t e ∧ t.rip = powerBase base + 0xb2#64 ∧
      t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = BitVec.ofNat 64 i.val ∧
      RoundResources base auth u e ∧ u.regs.get .rsp = s.regs.get .rsp ∧
      (e.value.testBit i.val = true → u.rip = powerBase base + 0xc8#64) := by
  have rhs : (readLimbs s.mem (s.regs.get .rsp + BitVec.ofNat 64 ProductSite.square.right)).value = encodeValue current := by
    change (readLimbs s.mem (s.regs.get .rsp + 0#64)).value = _
    rw [BitVec.add_zero]
    exact value
  let t := squared s
  let u := inspected s
  have sq := r.multiply .square pc current current value rhs
  have pos : t.rip = powerBase base + 0xb2#64 := sq.registers.pc
  have target : canonical (t.rip + (22#64 + TestKind.round.displacement)) = true := by
    rw [pos, BitVec.add_assoc]
    exact r.branch_target 0xda (by decide +kernel)
  have idx : t.regs.get .r12 = BitVec.ofNat 64 i.val := sq.registers.counter.trans count
  have seen := read_exponent_effect .round t i sq.memory.live idx sq.memory.exponent target
  have stack : u.regs.get .rsp = t.regs.get .rsp :=
    read_exponent_keeps .round t _ (by decide) (by decide) sq.memory.live i idx target
  refine ⟨sq.memory, pos, sq.registers.exponent, idx,
    sq.memory.after_control seen.2.1 seen.2.2.1 stack seen.2.2.2.2,
    stack.trans sq.registers.stack, ?_⟩
  intro bit
  have moved : u.rip = t.rip + (if TestKind.round.taken (e.value.testBit i.val) then
    22#64 + TestKind.round.displacement else 22#64) := seen.1
  rw [moved, bit, pos]
  simp only [TestKind.taken, Bool.not_true, Bool.false_eq_true, if_false, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem RoundResources.round_public {base : Val} {authL authR : Authority} {s t : Cpu} {e : ExponentWords}
    (left : RoundResources base authL s e) (right : RoundResources base authR t e)
    (ps : s.rip = powerBase base + 0xa1#64) (pt : t.rip = powerBase base + 0xa1#64)
    (ptr : RoundPointers s t) (i : Fin 256)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (it : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (a b u v : Fr)
    (inputS : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (bt : (readLimbs t.mem (copyAddress t)).value = encodeValue b)
    (us : (readLimbs s.mem (accumulator s)).value = encodeValue u)
    (vt : (readLimbs t.mem (accumulator t)).value = encodeValue v) :
    roundEvents s (e.value.testBit i.val) = roundEvents t (e.value.testBit i.val) := by
  have sq := (left.product .square ps).public (right.product .square pt) ptr.stack
  obtain ⟨ls, lpc, lp, li, lu, lsp, lpos⟩ := left.inspect ps i indexS u us
  obtain ⟨rs, rpc, rp, ri, ru, rsp, rpos⟩ := right.inspect pt i it v vt
  have control := TestKind.round.public i ls.live rs.live (lpc.trans rpc.symm)
    (lp.trans (ptr.exponent.trans rp.symm)) li ri
  have effectL := left.before_latch ps i a u indexS inputS us
  have effectR := right.before_latch pt i b v it bt vt
  have latch := TestKind.round.latch_public effectL.resources.live effectR.resources.live (effectL.pc.trans effectR.pc.symm)
  have mul :
      (if e.value.testBit i.val then ProductSite.multiply.events (inspected s) else []) =
      (if e.value.testBit i.val then ProductSite.multiply.events (inspected t) else []) := by
    cases bit : e.value.testBit i.val with
    | false => simp only [Bool.false_eq_true, if_false]
    | true =>
      simp only [if_true]
      exact (lu.product .multiply (lpos bit)).public (ru.product .multiply (rpos bit))
        (lsp.trans (ptr.stack.trans rsp.symm))
  unfold roundEvents beforeLatchEvents
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append sq control) mul) latch

set_option maxRecDepth 8192 in
theorem RoundResources.loop_public {base : Val} {authL authR : Authority} {s t : Cpu} {e : ExponentWords}
    (left : RoundResources base authL s e) (right : RoundResources base authR t e)
    (ps : s.rip = powerBase base + 0xa1#64) (pt : t.rip = powerBase base + 0xa1#64)
    (ptr : RoundPointers s t) (n : Nat) (fits : n < 256)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 n) (it : t.regs.get .r12 = BitVec.ofNat 64 n)
    (a b u v : Fr)
    (inputS : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (bt : (readLimbs t.mem (copyAddress t)).value = encodeValue b)
    (us : (readLimbs s.mem (accumulator s)).value = encodeValue u)
    (vt : (readLimbs t.mem (accumulator t)).value = encodeValue v) :
    loopEventsFor e (n + 1) s = loopEventsFor e (n + 1) t := by
  induction n generalizing s t u v with
  | zero =>
    simpa only [loopEventsFor, List.append_nil] using
      left.round_public right ps pt ptr (⟨0, by decide⟩ : Fin 256) indexS it a b u v inputS bt us vt
  | succ n recurse =>
    let i : Fin 256 := ⟨n + 1, by omega⟩
    let sl := afterRound s (e.value.testBit (n + 1))
    let tr := afterRound t (e.value.testBit (n + 1))
    have publicRound := left.round_public right ps pt ptr i indexS it a b u v inputS bt us vt
    have l := left.step ps i a u indexS inputS us
    have r := right.step pt i b v it bt vt
    have pcL : sl.rip = powerBase base + 0xa1#64 := by simpa [i] using l.pc
    have pcR : tr.rip = powerBase base + 0xa1#64 := by simpa [i] using r.pc
    have idxL : sl.regs.get .r12 = BitVec.ofNat 64 n := by
      rw [show sl.regs.get .r12 = _ from l.count, show i.val = n + 1 from rfl,
        BitVec.ofNat_add, BitVec.add_sub_cancel]
    have idxR : tr.regs.get .r12 = BitVec.ofNat 64 n := by
      rw [show tr.regs.get .r12 = _ from r.count, show i.val = n + 1 from rfl,
        BitVec.ofNat_add, BitVec.add_sub_cancel]
    have same : RoundPointers sl tr := ⟨l.stack.trans (ptr.stack.trans r.stack.symm),
      l.exponent.trans (ptr.exponent.trans r.exponent.symm)⟩
    have tail := recurse l.resources r.resources pcL pcR same (by omega) idxL idxR _ _ l.input r.input l.value r.value
    exact congrArg₂ List.append publicRound tail

end Crypto.Kzg.FrInverse.X86_64
