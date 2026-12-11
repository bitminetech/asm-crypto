import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86UnalignedControl
import Proofs.SHA512Update.X86Return

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess updateFetch UpdateTailPlacement TailCopyInput TailCopyPlacement tailCopyStart tailCopied tailReturned tailCopyPrefix_effect)

def slowExit (s : Cpu) := run slowGate s

structure SlowFinish (root : Val) (rights : Authority) (entry s : Cpu) (n : Nat) : Prop where
  pc : s.rip = root + 176#64 + 231#64
  live : s.ms = none
  small : (s.regs.get .r12).toNat < 128
  jump : canonical (s.rip - 53#64) = true
  gate : RepairedUpdateAccess (root + 176#64) rights s slowGate
  tail : UpdateTailPlacement (root + 176#64) rights (slowExit s) n
  input : TailCopyInput (tailCopyStart (slowExit s)) n
  close : ReturnPlacement (root + 176#64) rights entry (tailCopied (slowExit s) n)

theorem slow_exit_returns {root rights entry s n} (g : SlowFinish root rights entry s n) :
    let t := slowExit s
    let out := tailReturned t n
    ReturnResult entry (tailCopied t n) out ∧
      (∀ i : Fin n, out.mem.read (s.regs.get .rbx + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (s.regs.get .rbx + 72#64)).toNat → out.mem.read p = s.mem.read p) := by
  obtain ⟨_, regs, mem, live⟩ := slow_gate_tail g.live g.pc g.small g.jump
  change (slowExit s).regs = s.regs at regs
  change (slowExit s).mem = s.mem at mem
  obtain ⟨_, abi, copied, frame⟩ := tail_returns g.tail live g.input g.close
  exact ⟨abi, by simpa only [regs, mem] using copied, by simpa only [regs, mem] using frame⟩

private theorem tail_args_observed {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) : blockObservation updateCopyArgsCode s = blockObservation updateCopyArgsCode t := by
  simp (config := {decide := true}) [updateCopyArgsCode, blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, ls, lt,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, BitVec.add_assoc, pc]

theorem tail_return_matched {root a b entryS entryT s t n}
    (left : UpdateTailPlacement (root + 176#64) a s n) (right : UpdateTailPlacement (root + 176#64) b t n)
    (readyS : TailCopyInput (tailCopyStart s) n) (readyT : TailCopyInput (tailCopyStart t) n)
    (endS : ReturnPlacement (root + 176#64) a entryS (tailCopied s n))
    (endT : ReturnPlacement (root + 176#64) b entryT (tailCopied t n))
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (same : SlowPublic s t) :
    ∃ es, UpdateReplay root a s es (tailReturned s n) ∧ UpdateReplay root b t es (tailReturned t n) ∧ es.length ≤ 16 * n + 40 := by
  obtain ⟨args, argS, argT, argsCost⟩ := matchedFragment (updateFetch root) left.args right.args (tail_args_observed ls lt pc)
  change UpdateReplay root a s args (tailCopyStart s) at argS
  change UpdateReplay root b t args (tailCopyStart t) at argT
  have x : UpdateCopyArgsView s (tailCopyStart s) := updateCopyArgs_effect s ls
  have y : UpdateCopyArgsView t (tailCopyStart t) := updateCopyArgs_effect t lt
  have copyPC := x.pc.trans ((congrArg (· + 11#64) pc).trans y.pc.symm)
  have ptr := x.source.trans (same.source.trans y.source.symm)
  have dest := x.dest.trans ((congrArg (· + 72#64) same.context).trans y.dest.symm)
  have ps : TailCopyPlacement (root + 176#64) a (tailCopyStart s) n := ⟨left.test, left.data, left.back⟩
  have pt : TailCopyPlacement (root + 176#64) b (tailCopyStart t) n := ⟨right.test, right.data, right.back⟩
  obtain ⟨_, ev, cs, ct, copyCost⟩ := Crypto.SHA512Blocks.X86_64.Caller.copyDone_linkedReplayPublic_count
    n ps pt readyS readyT ⟨copyPC, ptr, dest⟩
  have copyS : UpdateReplay root a (tailCopyStart s) ev (tailCopied s n) :=
    UpdateReplay.fromScalar (routine := .update) (updateFetch root) cs
  have copyT : UpdateReplay root b (tailCopyStart t) ev (tailCopied t n) :=
    UpdateReplay.fromScalar (routine := .update) (updateFetch root) ct
  have cx := tailCopyPrefix_effect (tailCopyStart s) readyS n (Nat.le_refl _)
  have cy := tailCopyPrefix_effect (tailCopyStart t) readyT n (Nat.le_refl _)
  have xs := copyTest_effect _ cx.live (by rw [cx.pc]; exact readyS.exit)
  have yt := copyTest_effect _ cy.live (by rw [cy.pc]; exact readyT.exit)
  have outPC : (tailCopied s n).rip = (tailCopied t n).rip := by
    unfold tailCopied
    rw [xs.pc, yt.pc, cx.pc, cy.pc, cx.left, cy.left, copyPC]
  have outSP : (tailCopied s n).regs.get .rsp = (tailCopied t n).regs.get .rsp := by
    unfold tailCopied
    rw [xs.registers, yt.registers, cx.stack, cy.stack, x.stack, y.stack, same.stack]
  obtain ⟨_, rs, rt, retCost⟩ := return_matched endS endT xs.live yt.live outPC outSP
  refine ⟨_, (argS.append copyS).append rs, (argT.append copyT).append rt, ?_⟩
  simp only [List.length_append, argsCost]
  have : updateCopyArgsCode.length ≤ 8 := by decide +kernel
  omega

theorem slow_exit_matched {root a b entryS entryT s t n}
    (left : SlowFinish root a entryS s n) (right : SlowFinish root b entryT t n) (same : SlowPublic s t) :
    ∃ es, UpdateReplay root a s es (tailReturned (slowExit s) n) ∧
      UpdateReplay root b t es (tailReturned (slowExit t) n) ∧ es.length ≤ 16 * n + 48 := by
  obtain ⟨px, regsS, _, liveS⟩ := slow_gate_tail left.live left.pc left.small left.jump
  obtain ⟨py, regsT, _, liveT⟩ := slow_gate_tail right.live right.pc right.small right.jump
  obtain ⟨_, gs, gt, gateCost⟩ := matchedFragment (updateFetch root) left.gate right.gate
    (slow_gate_observed left.live right.live (left.pc.trans right.pc.symm))
  have p : SlowPublic (slowExit s) (slowExit t) := by
    unfold slowExit
    constructor
    · rw [regsS, regsT]; exact same.source
    · rw [regsS, regsT]; exact same.context
    · rw [regsS, regsT]; exact same.stack
  obtain ⟨_, rs, rt, tailCost⟩ := tail_return_matched left.tail right.tail left.input right.input left.close right.close
    liveS liveT (px.trans py.symm) p
  refine ⟨_, gs.append rs, gt.append rt, ?_⟩
  simp only [List.length_append, gateCost]
  have : slowGate.length ≤ 8 := by decide +kernel
  omega

end Crypto.SHA512Update.X86_64
