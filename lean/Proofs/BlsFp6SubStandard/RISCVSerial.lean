import Proofs.BlsFp6SubStandard.RISCVRun

namespace Crypto.BlsFp6SubStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.BlsFp2SubStandard.RISCV64 (enter leave entered returned SerialResult)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def lowEntry (s : CPU) : CPU := invoked s.pc 0 (entered s)
def midReady (s : CPU) : CPU := expansion 1 (native (lowEntry s))
def midEntry (s : CPU) : CPU := invoked s.pc 1 (midReady s)
def highReady (s : CPU) : CPU := expansion 2 (native (midEntry s))
def highEntry (s : CPU) : CPU := invoked s.pc 2 (highReady s)
def finish (s : CPU) : CPU := returned (native (highEntry s))

def trace (s : CPU) : List (List Access) :=
  observations enter s ++ observations [branch 16] (entered s) ++ childTrace (lowEntry s) ++
    observations (args 96) (native (lowEntry s)) ++ observations [branch 32] (midReady s) ++ childTrace (midEntry s) ++
    observations (args 192) (native (midEntry s)) ++ observations [branch 48] (highReady s) ++ childTrace (highEntry s) ++
    observations leave (native (highEntry s))

def stepCount : Nat := enter.length + (args 96).length + (args 192).length + leave.length +
  3 * (1 + Crypto.BlsFp2SubStandard.RISCV64.stepCount)

theorem trace_size (s : CPU) : (trace s).length = stepCount := by
  simp only [trace, stepCount, List.length_append, observations_length, List.length_cons, List.length_nil,
    Crypto.BlsFp2SubStandard.RISCV64.trace_size]
  omega

structure Run (s : CPU) : Prop where
  low : Ready s 0 (lowEntry s)
  mid : Ready s 1 (midEntry s)
  high : Ready s 2 (highEntry s)
  in0 : Inputs s (lowEntry s)
  in1 : Inputs s (midEntry s)
  in2 : Inputs s (highEntry s)
  res0 : SerialResult (lowEntry s) (native (lowEntry s))
  res1 : SerialResult (midEntry s) (native (midEntry s))
  res2 : SerialResult (highEntry s) (native (highEntry s))
  lowPath : ∃ e, Path s s e (lowEntry s)
  midPath : ∃ e, Path s s e (midEntry s)
  highPath : ∃ e, Path s s e (highEntry s)
  linked : Path s s (trace s) (finish s)

private theorem entry_input {base : Addr} (c : Resources base) :
    Inputs c.cpu (lowEntry c.cpu) := by
  have mem : (lowEntry c.cpu).mem = (entered c.cpu).mem := by
    change ((entered c.cpu).put 1#5 (resume c.cpu.pc 0)).mem = _
    exact Crypto.RISCV64.memory_put _ _ _
  have data := entry_inputs c
  constructor <;> intro p hit <;> rw [mem]
  · exact data.left p hit
  · exact data.right p hit
  · exact data.pool p hit

theorem run {base : Addr} (c : Resources base) : Run c.cpu := by
  let s := c.cpu
  have at0 := entered_position s
  have ready0 : Ready s 0 (lowEntry s) := invoke_ready at0
  have front := entry_path c
  have call0 := branch_path 0 (front.keeps_placed c.placed) at0.pc
  have first := front.append call0
  have inputs0 : Inputs s (lowEntry s) := entry_input c
  obtain ⟨lo, effect0⟩ := child_effect c first ready0 inputs0
  have after0 := first.append lo
  have pc0 := effect0.pc.trans ready0.link
  have sp0 := (effect0.registers 2 (by decide)).trans ready0.sp
  have data0 := child_inputs c ready0 effect0 inputs0
  have ptr0 := child_pointers (invoke_pointers 0 (entered_pointers s)) effect0
  have mid := cross_path 1 (by decide) (after0.keeps_placed c.placed) pc0
  have pre1 := after0.append mid
  have at1 : Positioned s 1 (midReady s) := cross_position 1 (by decide) pc0 sp0 ptr0
  have ready1 : Ready s 1 (midEntry s) := invoke_ready at1
  have call1 := branch_path 1 (pre1.keeps_placed c.placed) at1.pc
  have second := pre1.append call1
  have inputs1 : Inputs s (midEntry s) := cross_inputs 1 data0
  obtain ⟨middle, effect1⟩ := child_effect c second ready1 inputs1
  have after1 := second.append middle
  have pc1 := effect1.pc.trans ready1.link
  have sp1 := (effect1.registers 2 (by decide)).trans ready1.sp
  have data1 := child_inputs c ready1 effect1 inputs1
  have ptr1 := child_pointers (cross_pointers 1 ptr0) effect1
  have high := cross_path 2 (by decide) (after1.keeps_placed c.placed) pc1
  have pre2 := after1.append high
  have at2 : Positioned s 2 (highReady s) := cross_position 2 (by decide) pc1 sp1 ptr1
  have ready2 : Ready s 2 (highEntry s) := invoke_ready at2
  have call2 := branch_path 2 (pre2.keeps_placed c.placed) at2.pc
  have third := pre2.append call2
  have inputs2 : Inputs s (highEntry s) := cross_inputs 2 data1
  obtain ⟨upper, effect2⟩ := child_effect c third ready2 inputs2
  have after2 := third.append upper
  have pc2 := effect2.pc.trans ready2.link
  have sp2 := (effect2.registers 2 (by decide)).trans ready2.sp
  have tail := exit_path c after2 pc2 sp2
  exact ⟨ready0, ready1, ready2, inputs0, inputs1, inputs2, effect0, effect1, effect2,
    ⟨_, first⟩, ⟨_, second⟩, ⟨_, third⟩, after2.append tail⟩

end Crypto.BlsFp6SubStandard.RISCV64
