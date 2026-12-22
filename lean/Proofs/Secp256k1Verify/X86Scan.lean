import Proofs.Secp256k1Verify.X86Station

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

/-- The three values in the verifier's frame become available in order. -/
structure Progress (m : Arm64.Memory) (sp : BitVec 64) (d : Request)
    (q : PointMul.Point) (k : Nat) : Prop where
  peer : Coordinates m (sp + 0#64) q
  first : 1 ≤ k → (readLimbs m (sp + 544#64)).value = d.r
  second : 2 ≤ k → (readLimbs m (sp + 576#64)).value = d.z
  hash : 3 ≤ k → (readLimbs m (sp + 608#64)).value = d.e % order

structure Scan (base : BitVec 64) (a : Authority) (d : Request) (q : PointMul.Point) (k pos : Nat) (s : Cpu) : Prop
    extends Station base a d s where
  pc : s.rip = base + BitVec.ofNat 64 pos
  zero : s.regs.get .rbp = 0#64
  progress : Progress (byteView s.mem) (s.regs.get .rsp) d q k

structure Walk (base : BitVec 64) (a : Authority) (s : Cpu) (events : List Crypto.X86_64.Event) (t : Cpu) (limit : Nat) : Prop where
  path : LinkedReplay (family base) a s events t
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920
  cost : events.length ≤ limit

variable {base a d} {s t : Cpu}
variable {q k pos next n m ev}

theorem Walk.join {u es} (p : Walk base a s ev t n)
    (r : Walk base a t es u m) : Walk base a s (ev ++ es) u (n + m) := by
  have z := r.stable
  rw [p.stack] at z
  exact ⟨p.path.append r.path,r.stack.trans p.stack,r.output.trans p.output,
    p.stable.trans z,by rw [List.length_append];exact Nat.add_le_add p.cost r.cost⟩

theorem Scan.advance (h : Scan base a d q k pos s) (saved : Saved s t)
    (same : t.mem = s.mem) (pc : t.rip = base + BitVec.ofNat 64 next)
    (path : LinkedReplay (family base) a s ev t) (cost : ev.length ≤ n) :
    Walk base a s ev t n ∧ Scan base a d q k next t := by
  refine ⟨⟨path,saved.stack,saved.output,?_,cost⟩,
    h.keep saved same,pc,saved.flag.trans h.zero,?_⟩
  · rw [same]
    exact Stable.refl _ _ _
  · rw [same,saved.stack]
    exact h.progress

theorem Scan.store {off v} (h : Scan base a d q k pos s) (saved : Saved s t)
    (fits : off + 32 ≤ 832)
    (written : Sign.Stored (byteView s.mem) (byteView t.mem) (s.regs.get .rsp + BitVec.ofNat 64 off) v)
    (pc : t.rip = base + BitVec.ofNat 64 next)
    (path : LinkedReplay (family base) a s ev t) (cost : ev.length ≤ n)
    (progress : BufferUpdate (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 off 32 →
      Progress (byteView t.mem) (s.regs.get .rsp) d q (k+1)) :
    Walk base a s ev t n ∧ Scan base a d q (k+1) next t := by
  have change := slot_update h.context.point.mul.window.toSpace fits written.outside
  refine ⟨⟨path,saved.stack,saved.output,change.outside,cost⟩,
    h.step saved change.outside,pc,saved.flag.trans h.zero,?_⟩
  rw [saved.stack]
  exact progress change

end Crypto.Secp256k1.Verify.X86_64
