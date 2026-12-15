import Proofs.Secp256k1LiftX.RISCVConclude

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 320000

open Crypto.RISCV64.Linked (Replay)

def rootBit (s : CPU) := decide (square (yMont (keyX s)) = rhsMont (keyX s))

attribute [local irreducible] yMont square rhsMont keyX

theorem rootBit_iff (s : CPU) : rootBit s = true ↔ validRoot s := decide_eq_true_iff

structure Computed (base : BitVec 64) (s t : CPU) : Prop where
  regs : Registers base s t
  frame : (storage base s).Frame t.mem s.mem (opened s).mem
  next : t.pc = base + 682#64
  success : validRoot s → t.reg 10 = 0#64 ∧
    pointBytes t.mem (outputBuffer s).base = output (xMont (keyX s)) (chosen (UInt8.ofBitVec (keyTag s)) (keyX s))
  failure : ¬validRoot s → t.reg 10 = 5#64

theorem Invocation.compute_point {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace}
    (path : Replay (imagesAt base) s trace u) (e : Engine base s u (staged (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset 0)) :
    ∃ t events, Replay (imagesAt base) u events t ∧ Recorded base s (actions (rootBit s) (matchesTag s)) events ∧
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

end Crypto.Secp256k1.LiftX.RISCV64
