import Proofs.Secp256k1LiftX.RISCVResult

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 170000

open Crypto.RISCV64.Linked (Replay)

inductive Observed (base : BitVec 64) (s : CPU) : List (List Crypto.RISCV64.Access) → Prop where
  | badTag (bad : ¬accepted (keyTag s)) : Observed base s (startTrace s)
  | badX (tag : accepted (keyTag s)) (large : ¬keyX s < prime) :
      Observed base s (startTrace s ++ rangeTrace s)
  | checked (tag : accepted (keyTag s)) (small : keyX s < prime) {arithmetic}
      (run : Recorded base s (actions (rootBit s) (matchesTag s)) arithmetic) :
      Observed base s (((startTrace s ++ rangeTrace s) ++ stageTrace (parsed s)) ++ arithmetic)

theorem Invocation.tag_ok {base : BitVec 64} {s : CPU} (c : Invocation base s) (tag : accepted (keyTag s)) :
    (dispatch s).pc = base + 56#64 := by
  rw [c.dispatched.next,if_pos tag]

attribute [local irreducible] agrees parsed dispatch keyX keyTag

theorem Invocation.body {base : BitVec 64} {s : CPU} (c : Invocation base s) :
    ∃ t events, Replay (imagesAt base) s events t ∧ Observed base s events ∧ Result base s t := by
  refine Or.elim (Classical.em (accepted (keyTag s))) (fun tag => ?_) (fun tag => ?_)
  · have site := c.tag_ok tag
    have d := c.parse site
    have front := c.start_path.append (c.parse_path site)
    refine Or.elim (Classical.em (keyX s < prime)) (fun small => ?_) (fun small => ?_)
    · obtain ⟨store,ready,next⟩ := c.stage_path front d small
      have path := front.append store
      obtain ⟨t,events,rest,obs,done⟩ := c.compute_point path ready next
      exact ⟨t,_,path.append rest,.checked tag small obs,done.result tag small⟩
    · have rejectedX := rejected (s := s) (m := (parsed s).mem) (fun h => small h.2.1) d.status
      exact ⟨_,_,front,.badX tag small,d.engine.regs,d.engine.frame,
        d.next.trans (congrArg (base + ·) (if_neg small)),rejectedX⟩
  · have first := c.dispatch_engine
    have rejectedTag := rejected (s := s) (m := (dispatch s).mem) (fun h => tag h.1) c.dispatched.status
    exact ⟨_,_,c.start_path,.badTag tag,first.regs,first.frame,
      c.dispatched.next.trans (congrArg (base + ·) (if_neg tag)),rejectedTag⟩

end Crypto.Secp256k1.LiftX.RISCV64
