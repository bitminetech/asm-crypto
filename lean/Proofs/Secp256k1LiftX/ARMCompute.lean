import Proofs.Secp256k1LiftX.ARMConclude

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 320000

open Crypto.ARM64.Linked (LinkedExecution)

def rootBit (s : State) := decide (square (yMont (keyX s)) = rhsMont (keyX s))

attribute [local irreducible] yMont square rhsMont keyX

theorem rootBit_iff (s : State) : rootBit s = true ↔ validRoot s := decide_eq_true_iff

structure Computed (base : BitVec 64) (s t : State) : Prop where
  regs : Registers base s t
  frame : (storage base s).Frame t.mem s.mem (opened s).mem
  next : t.pc = base + 444#64
  success : validRoot s → t.readReg64 .x0 = 0#64 ∧
    pointBytes t.mem (outputBuffer s).base = output (xMont (keyX s)) (chosen (UInt8.ofBitVec (keyTag s)) (keyX s))
  failure : ¬validRoot s → t.readReg64 .x0 = 5#64

theorem Invocation.compute_point {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace}
    (path : LinkedExecution (imageAt base) s trace u) (e : Engine base s u (staged (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset 0)) :
    ∃ t events, LinkedExecution (imageAt base) u events t ∧ Recorded base s (actions (rootBit s) (matchesTag s)) events ∧
      Computed base s t := by
  obtain ⟨v,tr,r,h,f,p⟩ := c.run_root path e site
  have front := path.append r
  obtain ⟨scan,g,status,yes,no⟩ := c.check_root front f p
  cases bit : rootBit s with
  | false =>
    have fail : ¬validRoot s := fun ok => Bool.false_ne_true (bit.symm.trans ((rootBit_iff s).mpr ok))
    have obs := ActionEvents.block .root (afterRoot false) f.regs p g.regs (no fail)
    refine ⟨_,_,r.append scan,?_,g.regs,g.frame,no fail,fun ok => (fail ok).elim,fun _ => status⟩
    simp only [actions,Bool.false_eq_true,↓reduceIte,List.append_nil]
    exact h.record.append (.single obs)
  | true =>
    have ok := (rootBit_iff s).mp bit
    have obs := ActionEvents.block .root (afterRoot true) f.regs p g.regs (yes ok)
    obtain ⟨t,events,done,recorder,k,success,next⟩ := c.success_path (front.append scan) g (yes ok)
    refine ⟨_,_,(r.append scan).append done,(h.record.append (.single obs)).append recorder,
      k.regs,k.frame,next,fun _ => ⟨success,?_⟩,fun fail => (fail ok).elim⟩
    have values := k.holds
    unfold matchesTag at values
    have result := output_bytes (w := work s) (keyX s) (UInt8.ofBitVec (keyTag s)) values
    exact result

end Crypto.Secp256k1.LiftX.ARM64
