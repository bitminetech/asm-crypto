import Proofs.BlsFp2MulNrStandard.X86Tail

namespace Crypto.BlsFp2MulNrStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.BlsFpSub.X86_64.Standard (Result run x86Instructions fullCode)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def lowEntry (sha : Bool) (base : Val) (s : Cpu) : Cpu := invoked sha base false (entered s)
def lowDone (sha : Bool) (base : Val) (s : Cpu) : Cpu := run (lowEntry sha base s)
def upperPrep (sha : Bool) (base : Val) (s : Cpu) : Cpu := withArguments (lowDone sha base s)
def highEntry (sha : Bool) (base : Val) (s : Cpu) : Cpu := invoked sha base true (upperPrep sha base s)
def highDone (sha : Bool) (base : Val) (s : Cpu) : Cpu := Crypto.BlsFpAdd.X86_64.Standard.run (highEntry sha base s)
def native (sha : Bool) (base : Val) (s : Cpu) : Cpu := returned (highDone sha base s)

structure Run {sha : Bool} {base : Val} (c : Call sha base)
    (prologue low middle high epilogue : List Event) : Prop where
  entryReplay : Replay (bytes sha) base (clipped c) c.cpu enter prologue (entered c.cpu)
  entry : LinkedReplay (family sha base) (clipped c) c.cpu prologue (entered c.cpu)
  lowBranch : LinkedReplay (family sha base) (clipped c) (entered c.cpu) [callEvent sha false (entered c.cpu)]
    (lowEntry sha base c.cpu)
  lowReady : Ready c false (lowEntry sha base c.cpu)
  lowReplay : Crypto.BlsFpSub.X86_64.Standard.Replay x86Instructions (childBase sha base false) (childAuthority c false (lowEntry sha base c.cpu))
    (lowEntry sha base c.cpu) fullCode low (lowDone sha base c.cpu)
  lowPath : LinkedReplay (family sha base) (childAuthority c false (lowEntry sha base c.cpu))
    (lowEntry sha base c.cpu) low (lowDone sha base c.cpu)
  lowResult : Result (sub_call lowReady) (lowDone sha base c.cpu)
  upperReplay : Replay (bytes sha) base (clipped c) (lowDone sha base c.cpu) args middle (upperPrep sha base c.cpu)
  upper : LinkedReplay (family sha base) (clipped c) (lowDone sha base c.cpu) middle (upperPrep sha base c.cpu)
  highBranch : LinkedReplay (family sha base) (clipped c) (upperPrep sha base c.cpu) [callEvent sha true (upperPrep sha base c.cpu)]
    (highEntry sha base c.cpu)
  highReady : Ready c true (highEntry sha base c.cpu)
  highReplay : Replay Crypto.BlsFpAdd.X86_64.Standard.x86Instructions (childBase sha base true) (childAuthority c true (highEntry sha base c.cpu))
    (highEntry sha base c.cpu) Crypto.BlsFpAdd.X86_64.Standard.fullCode high (highDone sha base c.cpu)
  highPath : LinkedReplay (family sha base) (childAuthority c true (highEntry sha base c.cpu))
    (highEntry sha base c.cpu) high (highDone sha base c.cpu)
  highResult : Crypto.BlsFpAdd.X86_64.Standard.Result (add_call highReady) (highDone sha base c.cpu)
  tailReplay : Replay (bytes sha) base (clipped c) (highDone sha base c.cpu) leave epilogue (native sha base c.cpu)
  tail : LinkedReplay (family sha base) (clipped c) (highDone sha base c.cpu) epilogue (native sha base c.cpu)

theorem build_run {sha : Bool} {base : Val} (c : Call sha base) :
    ∃ head low middle high tail, Run c head low middle high tail := by
  obtain ⟨front, frontReplay, entry⟩ := entry_segment c
  obtain ⟨branch0, ready0⟩ := ready_from_path c entry (entered_position c)
  obtain ⟨part0, native0, path0, result0⟩ := low_result c ready0
  have beforeMiddle := (entry.append branch0).append (weaken path0 (child_subset c false _))
  obtain ⟨pc0, sp0⟩ := low_return ready0 result0
  obtain ⟨bridge, bridgeReplay, middle⟩ := upper_segment c beforeMiddle pc0 result0.live
  obtain ⟨a, b, output⟩ := low_bases c _ ready0 result0
  have pos := upper_position c _ pc0 sp0 result0.live a b output
  obtain ⟨branch1, ready1⟩ := ready_from_path c (beforeMiddle.append middle) pos
  obtain ⟨part1, native1, path1, result1⟩ := high_result c ready1
  obtain ⟨pc1, sp1⟩ := high_return ready1 result1
  have beforeTail := ((beforeMiddle.append middle).append branch1).append (weaken path1 (child_subset c true _))
  obtain ⟨tail, lastReplay, last⟩ := tail_segment c beforeTail pc1 sp1 result1.live
  exact ⟨front, part0, bridge, part1, tail, frontReplay, entry, branch0, ready0, native0, path0, result0,
    bridgeReplay, middle, branch1, ready1, native1, path1, result1, lastReplay, last⟩

theorem Run.before_tail {sha : Bool} {base : Val} {c : Call sha base}
    {head low middle high tail : List Event} (r : Run c head low middle high tail) :
    LinkedReplay (family sha base) (clipped c) c.cpu
      (((((head ++ [callEvent sha false (entered c.cpu)]) ++ low) ++ middle) ++
        [callEvent sha true (upperPrep sha base c.cpu)]) ++ high) (highDone sha base c.cpu) :=
  ((((r.entry.append r.lowBranch).append (weaken r.lowPath (child_subset c false _))).append r.upper).append
    r.highBranch).append (weaken r.highPath (child_subset c true _))

end Crypto.BlsFp2MulNrStandard.X86_64
