import Proofs.Secp256k1Verify.RISCVStation

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

/-- The three values in the verifier's frame become available in order. -/
structure Progress (m : Arm64.Memory) (sp : BitVec 64) (d : Request)
    (q : PointMul.Point) (k : Nat) : Prop where
  peer : Coordinates m (sp + 0#64) q
  first : 1 ≤ k → (readLimbs m (sp + 544#64)).value = d.r
  second : 2 ≤ k → (readLimbs m (sp + 576#64)).value = d.z
  hash : 3 ≤ k → (readLimbs m (sp + 608#64)).value = d.e % order

structure Scan (base : BitVec 64) (d : Request) (q : PointMul.Point) (k pos : Nat) (s : CPU) : Prop
    extends Station base d s where
  pc : s.pc = base + BitVec.ofNat 64 pos
  zero : s.reg 21 = 0#64
  progress : Progress s.mem (s.reg 2) d q k

structure Walk (base : BitVec 64) (s : CPU) (events : List (List Crypto.RISCV64.Access)) (t : CPU) (limit : Nat) : Prop where
  path : Replay (program base) s events t
  stack : t.reg 2 = s.reg 2
  output : t.reg 20 = s.reg 20
  stable : Stable s.mem t.mem (s.reg 2) 992
  cost : events.length ≤ limit

variable {base d} {s t : CPU}
variable {q k pos next n m ev}

theorem Walk.join {u es} (p : Walk base s ev t n)
    (r : Walk base t es u m) : Walk base s (ev ++ es) u (n + m) := by
  have z := r.stable
  rw [p.stack] at z
  exact ⟨p.path.append r.path,r.stack.trans p.stack,r.output.trans p.output,
    p.stable.trans z,by rw [List.length_append];exact Nat.add_le_add p.cost r.cost⟩

theorem Scan.advance (h : Scan base d q k pos s) (saved : Saved s t)
    (same : t.mem = s.mem) (pc : t.pc = base + BitVec.ofNat 64 next)
    (path : Replay (program base) s ev t) (cost : ev.length ≤ n) :
    Walk base s ev t n ∧ Scan base d q k next t := by
  refine ⟨⟨path,saved.stack,saved.output,?_,cost⟩,
    h.keep saved same,pc,saved.flag.trans h.zero,?_⟩
  · rw [same]
    exact Stable.refl _ _ _
  · rw [same,saved.stack]
    exact h.progress

theorem Scan.store {off v} (h : Scan base d q k pos s) (saved : Saved s t)
    (fits : off + 32 ≤ 832)
    (written : Sign.Stored s.mem t.mem (s.reg 2 + BitVec.ofNat 64 off) v)
    (pc : t.pc = base + BitVec.ofNat 64 next)
    (path : Replay (program base) s ev t) (cost : ev.length ≤ n)
    (progress : BufferUpdate s.mem t.mem (s.reg 2) 992 off 32 →
      Progress t.mem (s.reg 2) d q (k+1)) :
    Walk base s ev t n ∧ Scan base d q (k+1) next t := by
  have change := slot_update h.context.point.mul.window.toSpace fits written.outside
  refine ⟨⟨path,saved.stack,saved.output,change.outside,cost⟩,
    h.step saved change.outside path,pc,saved.flag.trans h.zero,?_⟩
  rw [saved.stack]
  exact progress change

end Crypto.Secp256k1.Verify.RISCV64
