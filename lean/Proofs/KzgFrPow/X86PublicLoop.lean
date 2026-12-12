import Proofs.KzgFrPow.X86Loop
import Proofs.KzgFrPow.X86ProductPublic

noncomputable section

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrPow (ExponentWords)
open EthLib.Cryptography.Bls (Fr)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse (encodeValue)

structure RoundPointers (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  exponent : s.regs.get .rbp = t.regs.get .rbp

theorem RoundResources.inspect {base : Val} {auth : Authority} {s : Cpu} {e : ExponentWords} (r : RoundResources base auth s e)
    (pc : s.rip = base + 0xa1#64) (i : Fin 256) (count : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    :
    let t := squared s
    let u := inspected s
    RoundResources base auth t e ∧ t.rip = base + 0xb3#64 ∧
      t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .r12 = BitVec.ofNat 64 i.val ∧
      RoundResources base auth u e ∧ u.regs.get .rsp = s.regs.get .rsp ∧
      u.rip = base + (if e.value.testBit i.val then 0xc9#64 else 0xde#64) := by
  let t := squared s
  let u := inspected s
  have product := r.product .square pc
  have sq := product.retire_registers.2
  have memory := r.after_product product
    (by rw [product.square_keeps_acc r.memory]; exact r.memory.accumulatorCanonical)
  have pos : t.rip = base + 0xb3#64 := sq.pc
  have target : canonical (t.rip + (22#64 + TestKind.round.displacement)) = true := by
    rw [pos, BitVec.add_assoc]
    exact r.branch_target 0xde (by decide +kernel)
  have idx : t.regs.get .r12 = BitVec.ofNat 64 i.val := sq.counter.trans count
  have seen := read_exponent_effect .round t i memory.live idx memory.exponent target
  have stack : u.regs.get .rsp = t.regs.get .rsp :=
    read_exponent_keeps .round t _ (by decide) (by decide) memory.live i idx target
  refine ⟨memory, pos, sq.exponent, idx,
    memory.after_control seen.2.1 seen.2.2.1 stack seen.2.2.2.2,
    stack.trans sq.stack, ?_⟩
  have moved : u.rip = t.rip + (if TestKind.round.taken (e.value.testBit i.val) then
    22#64 + TestKind.round.displacement else 22#64) := seen.1
  rw [moved, pos]
  cases bit : e.value.testBit i.val <;>
    simp [bit, TestKind.taken, TestKind.displacement, BitVec.add_assoc]

private theorem square_copy_public {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    powEvents copySquare s = powEvents copySquare t := by
  simp (config := {decide := true}) [powEvents, powAccessed, checkedSIMD, copySquare, atStack,
    Crypto.ChaCha20.X86_64.accessed, Crypto.ChaCha20.X86_64.accessForms,
    Crypto.X86_64.AccessForm.eval, step, Cpu.stopped, liveS, liveT,
    Op.lockIllegal, VMovKind.aligned, Ea.addr, Ea.offset, Cpu.setXmm, Cpu.setRip,
    Cpu.getXmm, Cpu.writeMem128, Cpu.writeMem, Cpu.getReg, pc, sp]

private theorem jump_public {s t : Cpu} (pc : s.rip = t.rip) :
    powEvents [skipCopy] s = powEvents [skipCopy] t := by
  change [(s.rip, skipCopy, [])] = [(t.rip, skipCopy, [])]
  rw [pc]

set_option maxRecDepth 8192 in
theorem RoundResources.round_public {base : Val} {authL authR : Authority} {s t : Cpu} {e : ExponentWords}
    (left : RoundResources base authL s e) (right : RoundResources base authR t e)
    (ps : s.rip = base + 0xa1#64) (pt : t.rip = base + 0xa1#64)
    (ptr : RoundPointers s t) (i : Fin 256)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (it : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (a b u v : Fr)
    (inputS : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (bt : (readLimbs t.mem (copyAddress t)).value = encodeValue b)
    (us : (readLimbs s.mem (accumulator s)).value = encodeValue u)
    (vt : (readLimbs t.mem (accumulator t)).value = encodeValue v) :
    roundEvents s (e.value.testBit i.val) = roundEvents t (e.value.testBit i.val) := by
  have sq := (left.product .square ps).public (right.product .square pt) ptr.stack
  obtain ⟨ls, lpc, lp, li, lu, lsp, lpos⟩ := left.inspect ps i indexS
  obtain ⟨rs, rpc, rp, ri, ru, rsp, rpos⟩ := right.inspect pt i it
  have control := TestKind.round.public i ls.live rs.live (lpc.trans rpc.symm)
    (lp.trans (ptr.exponent.trans rp.symm)) li ri
  have effectL := left.before_latch ps i a u indexS inputS us
  have effectR := right.before_latch pt i b v it bt vt
  have latch := TestKind.round.latch_public effectL.resources.live effectR.resources.live (effectL.pc.trans effectR.pc.symm)
  have mul :
      (if e.value.testBit i.val then ProductSite.multiply.events (inspected s) ++
        powEvents [skipCopy] (ProductSite.multiply.result (inspected s)) else powEvents copySquare (inspected s)) =
      (if e.value.testBit i.val then ProductSite.multiply.events (inspected t) ++
        powEvents [skipCopy] (ProductSite.multiply.result (inspected t)) else powEvents copySquare (inspected t)) := by
    have same := lsp.trans (ptr.stack.trans rsp.symm)
    have pc := lpos.trans rpos.symm
    cases bit : e.value.testBit i.val with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact square_copy_public lu.live ru.live pc same
    | true =>
      simp only [if_true]
      have l := lu.product .multiply (by simpa only [bit, if_true] using lpos)
      have r := ru.product .multiply (by simpa only [bit, if_true] using rpos)
      exact congrArg₂ List.append (l.public r same) (jump_public
        (l.retire_registers.2.pc.trans r.retire_registers.2.pc.symm))
  unfold roundEvents beforeLatchEvents
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append sq control) mul) latch

set_option maxRecDepth 8192 in
theorem RoundResources.loop_public {base : Val} {authL authR : Authority} {s t : Cpu} {e : ExponentWords}
    (left : RoundResources base authL s e) (right : RoundResources base authR t e)
    (ps : s.rip = base + 0xa1#64) (pt : t.rip = base + 0xa1#64)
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
    have pcL : sl.rip = base + 0xa1#64 := by simpa [i] using l.pc
    have pcR : tr.rip = base + 0xa1#64 := by simpa [i] using r.pc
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

end Crypto.Kzg.FrPow.X86_64
