import Proofs.AES128GHASH.RISCV64.Entry
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op)
open EthLib.Base.ByteOrder (ofBE)

private theorem run_append (s : CPU) (a b : List Op) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  simp only [runDecoded, List.foldl_append]

private theorem keeps (code : List Op) (s : CPU) (r : Reg)
    (checked : code.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
    (runDecoded code s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op there
  exact of_decide_eq_true (List.all_eq_true.mp checked op there)

structure EntryState (s out : CPU) : Prop where
  rolling : (limbsState out).input =
    ⟨BitVec.ofNat 64 (ofBE (octets out.mem (s.reg 10#5) 8)),
      BitVec.ofNat 64 (ofBE (octets out.mem (s.reg 10#5 + 8#64) 8))⟩
  highKey : out.reg 16#5 = BitVec.ofNat 64 (ofBE (octets out.mem (s.reg 11#5) 8))
  lowKey : out.reg 17#5 = BitVec.ofNat 64 (ofBE (octets out.mem (s.reg 11#5 + 8#64) 8))
  reduction : out.reg 9#5 = 0xe100000000000000#64
  stack : out.reg 2#5 = s.reg 2#5 - 32#64
  pc : out.pc = s.pc + 306#64
  memory : out.mem = (s.mem.write64 (s.reg 2#5 - 32#64 + 16#64) (s.reg 8#5)).write64
      (s.reg 2#5 - 32#64 + 24#64) (s.reg 9#5)

attribute [local irreducible] runDecoded

theorem enter_effect (s : CPU) : EntryState s (runDecoded enterCode s) := by
  let stacked := runDecoded stackEnter s
  let yLoaded := runDecoded (loadPair 14 15 10) stacked
  let hLoaded := runDecoded (loadPair 16 17 11) yLoaded
  let out := runDecoded reductionSetup hLoaded
  obtain ⟨stack, stackPC, stackMemory⟩ := stack_enter_effect s
  obtain ⟨yHi, yLo, yMem, yPC⟩ := load_pair_effect stacked 14 15 10
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide)
  obtain ⟨hHi, hLo, hMem, hPC⟩ := load_pair_effect yLoaded 16 17 11
    ⟨by decide, by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide)
  have yHigh : yLoaded.reg 14#5 = BitVec.ofNat 64 (ofBE (octets stacked.mem (stacked.reg 10#5) 8)) := yHi
  have yLow : yLoaded.reg 15#5 = BitVec.ofNat 64 (ofBE (octets stacked.mem (stacked.reg 10#5 + 8#64) 8)) := yLo
  have hHigh : hLoaded.reg 16#5 = BitVec.ofNat 64 (ofBE (octets yLoaded.mem (yLoaded.reg 11#5) 8)) := hHi
  have hLow : hLoaded.reg 17#5 = BitVec.ofNat 64 (ofBE (octets yLoaded.mem (yLoaded.reg 11#5 + 8#64) 8)) := hLo
  have saveStatePtr : stacked.reg 10#5 = s.reg 10#5 := keeps stackEnter s 10#5 (by decide +kernel)
  have saveKeyPtr : yLoaded.reg 11#5 = s.reg 11#5 :=
    (keeps (loadPair 14 15 10) stacked 11#5 (by decide +kernel)).trans
      (keeps stackEnter s 11#5 (by decide +kernel))
  have outMem : out.mem = hLoaded.mem := (congrArg CPU.mem (reduction_effect hLoaded)).trans rfl
  have ySameMem : out.mem = stacked.mem := outMem.trans (hMem.trans yMem)
  have hSameMem : out.mem = yLoaded.mem := outMem.trans hMem
  have outKeeps (r : Reg) (kept : reductionSetup.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
      out.reg r = hLoaded.reg r := keeps reductionSetup hLoaded r kept
  have x14 : out.reg 14#5 = yLoaded.reg 14#5 :=
    (outKeeps 14#5 (by decide +kernel)).trans (keeps (loadPair 16 17 11) yLoaded 14#5 (by decide +kernel))
  have x15 : out.reg 15#5 = yLoaded.reg 15#5 :=
    (outKeeps 15#5 (by decide +kernel)).trans (keeps (loadPair 16 17 11) yLoaded 15#5 (by decide +kernel))
  have layout : runDecoded enterCode s = out := by simp only [enterCode, run_append, out, hLoaded, yLoaded, stacked]
  rw [layout]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ySameMem.trans stackMemory⟩
  · change Limbs.mk (out.reg 14#5) (out.reg 15#5) = _
    rw [x14, x15, ySameMem, yHigh, yLow, saveStatePtr]
  · rw [outKeeps 16#5 (by decide +kernel), hHigh, saveKeyPtr, hSameMem]
  · rw [outKeeps 17#5 (by decide +kernel), hLow, saveKeyPtr, hSameMem]
  · change (runDecoded reductionSetup hLoaded).reg 9#5 = _
    rw [reduction_effect]
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  · exact (outKeeps 2#5 (by decide +kernel)).trans ((keeps (loadPair 16 17 11) yLoaded 2#5 (by decide +kernel)).trans
      ((keeps (loadPair 14 15 10) stacked 2#5 (by decide +kernel)).trans stack))
  · have next : out.pc = hLoaded.pc + 4#64 := (congrArg CPU.pc (reduction_effect hLoaded)).trans rfl
    have middle : hLoaded.pc = yLoaded.pc + 148#64 := hPC
    have initial : yLoaded.pc = stacked.pc + 148#64 := yPC
    rw [next, middle, initial, show stacked.pc = _ from stackPC]
    simp [BitVec.add_assoc]

def unchangedOnEntry : List Reg := [1, 3, 4, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

theorem entry_keeps (s : CPU) (r : Reg) (kept : r ∈ unchangedOnEntry) :
    (runDecoded enterCode s).reg r = s.reg r := by
  have all : unchangedOnEntry.all (fun r => enterCode.all
      (fun op => decide (op.registerTarget ≠ some r))) = true := by decide +kernel
  exact keeps enterCode s r (List.all_eq_true.mp all r kept)

#print axioms enter_effect
end AES128GHASH.RV64
