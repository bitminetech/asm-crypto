import Proofs.Secp256k1LiftX.X86Result

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 170000

open Crypto.X86_64.Linked (LinkedReplay)

inductive Observed (base : BitVec 64) (a : Authority) (s : Cpu) : List Crypto.X86_64.Event → Prop where
  | badTag (bad : ¬accepted (keyTag s)) : Observed base a s (startTrace s)
  | badX (tag : accepted (keyTag s)) (large : ¬keyX s < prime) :
      Observed base a s (startTrace s ++ rangeTrace s)
  | checked (tag : accepted (keyTag s)) (small : keyX s < prime) {arithmetic}
      (run : Recorded base a s (actions (rootBit s) (matchesTag s)) arithmetic) :
      Observed base a s (((startTrace s ++ rangeTrace s) ++ stageTrace (parsed s)) ++ arithmetic)

theorem Invocation.tag_ok {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (tag : accepted (keyTag s)) :
    (dispatch s).rip = base + 54#64 := by
  rw [c.dispatched.next,if_pos tag]

attribute [local irreducible] agrees parsed dispatch keyX keyTag

theorem Invocation.body {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    ∃ t events, LinkedReplay (family base) a s events t ∧ Observed base a s events ∧ Result base s t := by
  refine Or.elim (Classical.em (accepted (keyTag s))) (fun tag => ?_) (fun tag => ?_)
  · have site := c.tag_ok tag
    have d := c.parse site
    have front := c.start_path.append (c.parse_path site)
    refine Or.elim (Classical.em (keyX s < prime)) (fun small => ?_) (fun small => ?_)
    · obtain ⟨store,ready,next⟩ := c.stage_path front d small
      have path := front.append store
      obtain ⟨t,events,rest,obs,done⟩ := c.compute_point path ready next
      exact ⟨t,_,path.append rest,.checked tag small obs,done.result tag small⟩
    · have rejectedX := rejected (s := s) (m := (byteView (parsed s).mem)) (fun h => small h.2.1) d.status
      exact ⟨_,_,front,.badX tag small,d.engine.regs,d.engine.frame,
        d.next.trans (congrArg (base + ·) (if_neg small)),rejectedX⟩
  · have first := c.dispatch_engine
    have rejectedTag := rejected (s := s) (m := (byteView (dispatch s).mem)) (fun h => tag h.1) c.dispatched.status
    exact ⟨_,_,c.start_path,.badTag tag,first.regs,first.frame,
      c.dispatched.next.trans (congrArg (base + ·) (if_neg tag)),rejectedTag⟩

end Crypto.Secp256k1.LiftX.X86_64
