import Proofs.BlsFp2MulFpStandard.X86BaselineChild
import Proofs.BlsFp2MulFpStandard.X86ADXChild
import Proofs.BlsFp2MulFpStandard.X86Tail

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (Replay)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def run (sha : Bool) := if sha then ADXChild.run else BaselineChild.run
def leafTrace (sha : Bool) := if sha then ADXChild.trace else BaselineChild.trace
def leafSteps (sha : Bool) := if sha then Crypto.BlsFpMul.X86_64.ADX.stagedCode.length
  else Crypto.BlsFpMul.X86_64.StandardCall.stagedCode.length

theorem child_result {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool} {s : Cpu}
    (r : Ready c hi s) :
    LinkedReplay (family sha base) (clipped c) s (leafTrace sha s) (run sha s) ∧
      ScalarEffects r (run sha s) := by
  cases sha
  · exact ⟨(BaselineChild.child r).1, (BaselineChild.child r).2.1⟩
  · exact ⟨(ADXChild.child r).1, (ADXChild.child r).2.1⟩

def lowEntry (sha : Bool) (base : Val) (s : Cpu) : Cpu := invoked sha base false (entered s)
def lowDone (sha : Bool) (base : Val) (s : Cpu) : Cpu := run sha (lowEntry sha base s)
def upperPrep (sha : Bool) (base : Val) (s : Cpu) : Cpu := setUpper (lowDone sha base s)
def highEntry (sha : Bool) (base : Val) (s : Cpu) : Cpu := invoked sha base true (upperPrep sha base s)
def highDone (sha : Bool) (base : Val) (s : Cpu) : Cpu := run sha (highEntry sha base s)
def native (sha : Bool) (base : Val) (s : Cpu) : Cpu := returned (highDone sha base s)

structure Run {sha : Bool} {base : Val} (c : Call sha base)
    (prologue low middle high epilogue : List Event) : Prop where
  entryReplay : Replay (bytes sha) base (clipped c) c.cpu enter prologue (entered c.cpu)
  entry : LinkedReplay (family sha base) (clipped c) c.cpu prologue (entered c.cpu)
  lowBranch : LinkedReplay (family sha base) (clipped c) (entered c.cpu) [callEvent sha false (entered c.cpu)]
    (lowEntry sha base c.cpu)
  lowReady : Ready c false (lowEntry sha base c.cpu)
  lowTrace : low = leafTrace sha (lowEntry sha base c.cpu)
  lowPath : LinkedReplay (family sha base) (clipped c) (lowEntry sha base c.cpu) low (lowDone sha base c.cpu)
  lowResult : ScalarEffects lowReady (lowDone sha base c.cpu)
  upperReplay : Replay (bytes sha) base (clipped c) (lowDone sha base c.cpu) upperArgs middle (upperPrep sha base c.cpu)
  upper : LinkedReplay (family sha base) (clipped c) (lowDone sha base c.cpu) middle (upperPrep sha base c.cpu)
  highBranch : LinkedReplay (family sha base) (clipped c) (upperPrep sha base c.cpu) [callEvent sha true (upperPrep sha base c.cpu)]
    (highEntry sha base c.cpu)
  highReady : Ready c true (highEntry sha base c.cpu)
  highTrace : high = leafTrace sha (highEntry sha base c.cpu)
  highPath : LinkedReplay (family sha base) (clipped c) (highEntry sha base c.cpu) high (highDone sha base c.cpu)
  highResult : ScalarEffects highReady (highDone sha base c.cpu)
  tailReplay : Replay (bytes sha) base (clipped c) (highDone sha base c.cpu) leave epilogue (native sha base c.cpu)
  tail : LinkedReplay (family sha base) (clipped c) (highDone sha base c.cpu) epilogue (native sha base c.cpu)

theorem build_run {sha : Bool} {base : Val} (c : Call sha base) :
    ∃ head low middle high tail, Run c head low middle high tail := by
  obtain ⟨front, frontReplay, entry⟩ := entry_segment c
  obtain ⟨branch0, ready0⟩ := ready_from_path c entry (entered_position c)
  obtain ⟨path0, result0⟩ := child_result ready0
  let part0 := leafTrace sha (lowEntry sha base c.cpu)
  have beforeMiddle := (entry.append branch0).append path0
  have pc0 := result0.pc
  have sp0 := result0.stack
  obtain ⟨bridge, bridgeReplay, middle⟩ := upper_segment c beforeMiddle pc0 result0.live
  obtain ⟨a, b, output⟩ := low_bases c _ ready0 result0
  have pos := upper_position c _ pc0 sp0 result0.live a b output
  obtain ⟨branch1, ready1⟩ := ready_from_path c (beforeMiddle.append middle) pos
  obtain ⟨path1, result1⟩ := child_result ready1
  let part1 := leafTrace sha (highEntry sha base c.cpu)
  have pc1 := result1.pc
  have sp1 := result1.stack
  have beforeTail := ((beforeMiddle.append middle).append branch1).append path1
  obtain ⟨tail, lastReplay, last⟩ := tail_segment c beforeTail pc1 sp1 result1.live
  exact ⟨front, part0, bridge, part1, tail, frontReplay, entry, branch0, ready0, rfl, path0, result0,
    bridgeReplay, middle, branch1, ready1, rfl, path1, result1, lastReplay, last⟩

theorem Run.before_tail {sha : Bool} {base : Val} {c : Call sha base}
    {head low middle high tail : List Event} (r : Run c head low middle high tail) :
    LinkedReplay (family sha base) (clipped c) c.cpu
      (((((head ++ [callEvent sha false (entered c.cpu)]) ++ low) ++ middle) ++
        [callEvent sha true (upperPrep sha base c.cpu)]) ++ high) (highDone sha base c.cpu) :=
  ((((r.entry.append r.lowBranch).append r.lowPath).append r.upper).append
    r.highBranch).append r.highPath

end Crypto.BlsFp2MulFpStandard.X86_64
