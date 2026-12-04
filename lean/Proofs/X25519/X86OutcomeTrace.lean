import Proofs.X25519.X86Outcome
import Proofs.X25519Mul.X86Public

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.X86_64 (Event linear)
open Crypto.Poly1305.X86_64 (localAccesses operationChecked operation_checked)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe observe_pair)
open Crypto.X25519.Add.X86_64 (resultWords)

private theorem probe_pure (i : Instr) (inside : i ∈ computeProbe) (s : Cpu) :
    localAccesses s i = some [] := by
  simp only [computeProbe, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem commit_keeps_result_pointer (i : Instr) (inside : i ∈ commitOutput) (s : Cpu)
    (live : s.ms = none) : (step i s).regs.get .rbp = s.regs.get .rbp := by
  simp only [commitOutput, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [store, statusImm, step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem,
      Cpu.setReg, Cpu.setRip, Regs.get_set_ne]

private theorem commit_same_accesses (i : Instr) (inside : i ∈ commitOutput) (s t : Cpu)
    (address : s.regs.get .rbp = t.regs.get .rbp) : localAccesses s i = localAccesses t i := by
  simp only [commitOutput, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl <;>
    simp [store, statusImm, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, address]

def outputEvents (s : Cpu) : List Event :=
  let tested := execute computeProbe s
  let next := step skipOutput tested
  publicEvents computeProbe s ++ [(tested.rip, skipOutput, [])] ++
    (if tested.flags.zf then [] else publicEvents commitOutput next)

attribute [local irreducible] execute

set_option maxHeartbeats 2000000 in
theorem outcome_events_agree {s t : Cpu} (pc : s.rip = t.rip)
    (output : s.regs.get .rbp = t.regs.get .rbp)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (canonicalS : canonical (s.rip + 40#64) = true)
    (canonicalT : canonical (t.rip + 40#64) = true)
    (disclosed : zeroProbe (resultWords s) = 0#64 ↔ zeroProbe (resultWords t) = 0#64) :
    outputEvents s = outputEvents t := by
  let a := execute computeProbe s
  let b := execute computeProbe t
  obtain ⟨za, _, dstA, _, _, _, liveA, pcA⟩ := computeProbe_effect s liveS
  obtain ⟨zb, _, dstB, _, _, _, liveB, pcB⟩ := computeProbe_effect t liveT
  have front := pure_observe probe_pure (by decide +kernel) pc liveA liveB
  have samePC : a.rip = b.rip := pcA.trans ((congrArg (· + 17) pc).trans pcB.symm)
  have sameFlag : a.flags.zf = b.flags.zf := by
    change (execute computeProbe s).flags.zf = (execute computeProbe t).flags.zf
    rw [za, zb]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using disclosed
  have targetA : canonical (a.rip + 23#64) = true := by
    rw [show a.rip = s.rip + 17 from pcA, BitVec.add_assoc]
    exact canonicalS
  have targetB : canonical (b.rip + 23#64) = true := by
    rw [show b.rip = t.rip + 17 from pcB, BitVec.add_assoc]
    exact canonicalT
  have nextA := skipOutput_effect a liveA targetA
  have nextB := skipOutput_effect b liveB targetB
  change (publicEvents computeProbe s ++ [(a.rip, skipOutput, [])]) ++
      (if a.flags.zf then [] else publicEvents commitOutput (step skipOutput a)) =
    (publicEvents computeProbe t ++ [(b.rip, skipOutput, [])]) ++
      (if b.flags.zf then [] else publicEvents commitOutput (step skipOutput b))
  rw [front, samePC, sameFlag]
  cases h : b.flags.zf with
  | true => simp
  | false =>
    have aFalse : a.flags.zf = false := sameFlag.trans h
    simp only [h, Bool.false_eq_true, if_false, nextA, nextB, aFalse]
    have activeA : (a.setRip (a.rip + 2)).ms = none := liveA
    have activeB : (b.setRip (b.rip + 2)).ms = none := liveB
    have doneA := (commitOutput_effect (a.setRip (a.rip + 2)) activeA).2.2.2.1
    have doneB := (commitOutput_effect (b.setRip (b.rip + 2)) activeB).2.2.2.1
    have streaming :=
      observe_pair (ops := commitOutput) (s := a.setRip (a.rip + 2)) (t := b.setRip (b.rip + 2))
        (fun a b => a.regs.get .rbp = b.regs.get .rbp)
        (dstA.trans (output.trans dstB.symm)) (congrArg (· + 2) samePC) doneA doneB
    have converged := streaming (fun i hi => by
      have h : commitOutput.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
      have guard := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i hi)
      exact ⟨operation_checked guard.1, guard.2⟩)
      (fun i hi u v liveU liveV ptr =>
        ⟨commit_same_accesses i hi u v ptr,
          (commit_keeps_result_pointer i hi u liveU).trans
            (ptr.trans (commit_keeps_result_pointer i hi v liveV).symm)⟩)
    exact congrArg _ converged

end Crypto.X25519.Ladder.X86_64
