import Proofs.X25519.RISCV64SailOutcome
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations execute scalar Op)
open Crypto.Ed25519.Freeze.RISCV64 (outputWords)

theorem probe_observations (s : CPU) :
    observations computeProbe s =
      [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 4], [.fetch (s.pc + 8#64) 4],
       [.fetch (s.pc + 12#64) 2]] := by
  simp (config := {decide := true}) [computeProbe, observations, scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.put, BitVec.add_assoc]

def commitVisible (entry destination : BitVec 64) : List (List Access) :=
  [[.fetch entry 4, .write destination .double],
   [.fetch (entry + 4#64) 4, .write (destination + 8#64) .double],
   [.fetch (entry + 8#64) 4, .write (destination + 16#64) .double],
   [.fetch (entry + 12#64) 4, .write (destination + 24#64) .double],
   [.fetch (entry + 16#64) 2]]

theorem commit_observations (s : CPU) :
    observations commitOutput s = commitVisible s.pc (s.reg 18) := by
  simp (config := {decide := true}) [commitVisible, commitOutput, observations, scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

def outputEvents (s : CPU) : List (List Access) :=
  let tested := execute computeProbe s
  let next := skipOutput.step tested
  observations computeProbe s ++ [skipOutput.accesses tested] ++
    (if tested.reg 5 = 0#64 then [] else observations commitOutput next)

attribute [local irreducible] execute

set_option maxHeartbeats 1300000 in

theorem outcome_events_agree {s t : CPU} (pc : s.pc = t.pc)
    (destination : s.reg 18 = t.reg 18)
    (disclosed : zeroProbe (outputWords s) = 0#64 ↔ zeroProbe (outputWords t) = 0#64) :
    outputEvents s = outputEvents t := by
  let a := execute computeProbe s
  let b := execute computeProbe t
  obtain ⟨probeA, _, dstA, _, _, _, pcA⟩ := computeProbe_effect s
  obtain ⟨probeB, _, dstB, _, _, _, pcB⟩ := computeProbe_effect t
  have leftProbe : a.reg 5 = zeroProbe (outputWords s) := probeA
  have rightProbe : b.reg 5 = zeroProbe (outputWords t) := probeB
  have same : a.reg 5 = 0#64 ↔ b.reg 5 = 0#64 := by rw [leftProbe, rightProbe]; exact disclosed
  have branchPC : a.pc = b.pc := pcA.trans ((congrArg (· + 14) pc).trans pcB.symm)
  have branchAccess (state : CPU) : skipOutput.accesses state = [.fetch state.pc 4] := rfl
  change (observations computeProbe s ++ [skipOutput.accesses a]) ++
      (if a.reg 5 = 0#64 then [] else observations commitOutput (skipOutput.step a)) =
    (observations computeProbe t ++ [skipOutput.accesses b]) ++
      (if b.reg 5 = 0#64 then [] else observations commitOutput (skipOutput.step b))
  rw [probe_observations s, probe_observations t, pc, branchAccess a, branchAccess b, branchPC]
  by_cases zero : a.reg 5 = 0#64
  · rw [if_pos zero, if_pos (same.mp zero)]
  · have other : b.reg 5 ≠ 0#64 := fun q => zero (same.mpr q)
    rw [if_neg zero, if_neg other, skipOutput_effect, skipOutput_effect, if_neg zero, if_neg other,
      commit_observations, commit_observations]
    have result : a.reg 18 = b.reg 18 := dstA.trans (destination.trans dstB.symm)
    change _ ++ commitVisible (a.pc + 4) (a.reg 18) = _ ++ commitVisible (b.pc + 4) (b.reg 18)
    rw [branchPC, result]

end Crypto.X25519.Ladder.RISCV64
