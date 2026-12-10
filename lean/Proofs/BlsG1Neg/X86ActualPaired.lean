import Proofs.BlsG1Neg.X86ActualPath

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsG1Neg.X86_64 (replay_observes)

structure SamePublic {accelerated : Bool} {base : Val} (a b : Invocation accelerated base) : Prop where
  source : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  destination : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp

theorem paired {accelerated : Bool} {base : Val} (a b : Invocation accelerated base)
    (same : SamePublic a b) {x1 y1 z1 x2 y2 z2 : List Event}
    (one : Path a x1 y1 z1) (two : Path b x2 y2 z2) :
    x1 ++ [((prepared a.cpu).rip, callInstr accelerated, [⟨true, (prepared a.cpu).regs.get .rsp - 8#64, 8⟩])] ++ y1 ++ z1 =
    x2 ++ [((prepared b.cpu).rip, callInstr accelerated, [⟨true, (prepared b.cpu).regs.get .rsp - 8#64, 8⟩])] ++ y2 ++ z2 := by
  have atPc : a.cpu.rip = b.cpu.rip := a.pc.trans b.pc.symm
  have front : x1 = x2 := by
    rw [replay_observes one.enter, replay_observes two.enter, prefix_events _ a.live, prefix_events _ b.live,
      atPc, same.source, same.destination, same.stack]
  have pubA := call_public accelerated base a.cpu a.pc a.live a.childCanonical
  have pubB := call_public accelerated base b.cpu b.pc b.live b.childCanonical
  have addresses : Crypto.BlsFpNeg.X86_64.Standard.ActualRules.EntryPublic
      (called accelerated a.cpu) (called accelerated b.cpu) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pubA.1, pubB.1]
    · rw [pubA.2.1, pubB.2.1, same.stack]
    · rw [pubA.2.2.1, pubB.2.2.1, same.destination]
    · rw [pubA.2.2.2.1, pubB.2.2.2.1, same.stack]
  have field := Crypto.BlsFpNeg.X86_64.Standard.ActualRules.entry_public one.child two.child
    pubA.2.2.2.2.2 pubB.2.2.2.2.2 addresses pubA.1
  have rear : z1 = z2 := by
    rw [replay_observes one.finish, replay_observes two.finish, exit_events _ a.childSerial.2.1,
      exit_events _ b.childSerial.2.1, a.childSerial.2.2.1, b.childSerial.2.2.1,
      a.childSerial.2.2.2.1, b.childSerial.2.2.2.1, stageAddress, stageAddress, same.stack]
  have preA := prefix_public a.cpu a.live
  have preB := prefix_public b.cpu b.live
  rw [front, field, rear, preA.2.2.2.1, preB.2.2.2.1, atPc, preA.2.2.1, preB.2.2.1, same.stack]

#print axioms paired
end Crypto.BlsG1Neg.X86Profiles
