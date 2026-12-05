import Proofs.KzgFrInverse.ARMPublicStraight
import Proofs.KzgFrInverse.ARMPowerRun

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

theorem arithmetic_pair {base : Word} {s t ls rt : State}
    (a : ReadyForScan base s ls) (b : ReadyForScan base t rt)
    (stack : ls.sp = rt.sp) (table : ls.readReg64 .x20 = rt.readReg64 .x20)
    (prefixes : ∃ events, events.length = 24 ∧ LinkedExecution (imageAt base) s events ls ∧ LinkedExecution (imageAt base) t events rt) :
    ∃ events, events.length ≤ 114784 ∧ LinkedExecution (imageAt base) s events (runRounds 254 (scanResult ls)) ∧
      LinkedExecution (imageAt base) t events (runRounds 254 (scanResult rt)) := by
  have l : ScanReady base ls := ⟨a.site, a.resources.powerCode, a.resources.exponent, a.counter, a.resources.live⟩
  have r : ScanReady base rt := ⟨b.site, b.resources.powerCode, b.resources.exponent, b.counter, b.resources.live⟩
  obtain ⟨p, countA, ps, pt⟩ := prefixes
  obtain ⟨e, countB, scS, scT⟩ := paired_scan l r stack table
  obtain ⟨_, pcS, countS, frameS⟩ :=
    fixed_scan l.pc l.loaded l.counter l.exponent l.live
  obtain ⟨_, pcT, countT, frameT⟩ :=
    fixed_scan r.pc r.loaded r.counter r.exponent r.live
  have sameStack := frameS.stack.trans (stack.trans frameT.stack.symm)
  have sameTable := frameS.exponent.trans (table.trans frameT.exponent.symm)
  obtain ⟨f, countF, loopS, loopT⟩ := loop_paired (scanResult ls) (scanResult rt) 254 (by decide)
    (a.resources.after_control frameS) (b.resources.after_control frameT) pcS pcT sameStack sameTable countS countT
  have bound : ((p ++ e) ++ f).length ≤ 114784 := by rw [List.length_append, List.length_append, countA, countB]; omega
  exact ⟨(p ++ e) ++ f, bound, (ps.append scS).append loopS, (pt.append scT).append loopT⟩

attribute [local irreducible] initialized runRounds scanResult

theorem PowerInputs.paired_body {base : Word} {s t : State} (a : PowerInputs base s) (b : PowerInputs base t)
    (stack : s.sp = t.sp) (input : s.readReg64 .x1 = t.readReg64 .x1)
    (exponent : s.readReg64 .x2 = t.readReg64 .x2) :
    ∃ events, events.length ≤ 114784 ∧ LinkedExecution (imageAt base) s events (afterRounds s) ∧ LinkedExecution (imageAt base) t events (afterRounds t) := by
  have ga := a.initialization
  have gb := b.initialization
  have l := at_scan ga a.pc a.live a.power a.iteration_grants a.copied
  have r := at_scan gb b.pc b.live b.power b.iteration_grants b.copied
  have initial := init_paired ga gb a.pc b.pc a.power b.power a.live b.live stack input
  have expA := (initialization_result s ga).2.2.2.2.2.1
  have expB := (initialization_result t gb).2.2.2.2.2.1
  have localStack := congrArg (· - 160#64) stack
  have equality := l.stack.trans (localStack.trans r.stack.symm)
  exact arithmetic_pair l r equality (expA.trans (exponent.trans expB.symm)) initial

end Crypto.Kzg.FrInverse.ARM64
