import Proofs.Secp256k1Verify.ARMStation

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

/-- The three values in the verifier's frame become available in order. -/
structure Progress (m : Arm64.Memory) (sp : BitVec 64) (d : Request)
    (q : PointMul.Point) (k : Nat) : Prop where
  peer : Coordinates m (sp + 0#64) q
  first : 1 ≤ k → (readLimbs m (sp + 544#64)).value = d.r
  second : 2 ≤ k → (readLimbs m (sp + 576#64)).value = d.z
  hash : 3 ≤ k → (readLimbs m (sp + 608#64)).value = d.e % order

structure Scan (base : BitVec 64) (d : Request) (q : PointMul.Point) (k pos : Nat) (s : State) : Prop
    extends Station base d s where
  pc : s.pc = base + BitVec.ofNat 64 pos
  zero : s.readReg64 .x23 = 0#64
  progress : Progress s.mem (s.sp) d q k

structure Walk (base : BitVec 64) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation) (t : State) (limit : Nat) : Prop where
  path : LinkedExecution (program base) s events t
  stack : t.sp = s.sp
  output : t.readReg64 .x22 = s.readReg64 .x22
  platform : t.readReg64 .x18 = s.readReg64 .x18
  stable : Stable s.mem t.mem (s.sp) 928
  cost : events.length ≤ limit

variable {base d} {s t : State}
variable {q k pos next n m ev}

theorem Walk.join {u es} (p : Walk base s ev t n)
    (r : Walk base t es u m) : Walk base s (ev ++ es) u (n + m) := by
  have z := r.stable
  rw [p.stack] at z
  exact ⟨p.path.append r.path,r.stack.trans p.stack,r.output.trans p.output,r.platform.trans p.platform,
    p.stable.trans z,by rw [List.length_append];exact Nat.add_le_add p.cost r.cost⟩

theorem Scan.advance (h : Scan base d q k pos s) (saved : Saved s t)
    (same : t.mem = s.mem) (pc : t.pc = base + BitVec.ofNat 64 next)
    (path : LinkedExecution (program base) s ev t) (cost : ev.length ≤ n) :
    Walk base s ev t n ∧ Scan base d q k next t := by
  refine ⟨⟨path,saved.stack,saved.output,saved.platform,?_,cost⟩,
    h.keep saved same,pc,saved.flag.trans h.zero,?_⟩
  · rw [same]
    exact Stable.refl _ _ _
  · rw [same,saved.stack]
    exact h.progress

theorem Scan.store {off v} (h : Scan base d q k pos s) (saved : Saved s t)
    (fits : off + 32 ≤ 832)
    (written : Sign.Stored s.mem t.mem (s.sp + BitVec.ofNat 64 off) v)
    (pc : t.pc = base + BitVec.ofNat 64 next)
    (path : LinkedExecution (program base) s ev t) (cost : ev.length ≤ n)
    (progress : BufferUpdate s.mem t.mem (s.sp) 928 off 32 →
      Progress t.mem (s.sp) d q (k+1)) :
    Walk base s ev t n ∧ Scan base d q (k+1) next t := by
  have change := slot_update h.context.point.mul.window.toSpace fits written.outside
  refine ⟨⟨path,saved.stack,saved.output,saved.platform,change.outside,cost⟩,
    h.step saved change.outside path,pc,saved.flag.trans h.zero,?_⟩
  rw [saved.stack]
  exact progress change

end Crypto.Secp256k1.Verify.ARM64
