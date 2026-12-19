import Proofs.Secp256k1Verify.Filled
import Proofs.Secp256k1Verify.RISCVLiteralAccess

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

structure Setup (base : BitVec 64) (d : Request) (q : PointMul.Point) (k pos : Nat) (s : CPU) : Prop extends
    Scan base d q 3 pos s where
  filled : Filled s.mem (s.reg 2) k
  xy : k = 3 → s.reg 6 = (base + 6280#64)

variable {base d} {s t : CPU} {q : PointMul.Point} {k pos next n ev}

theorem Setup.place (h : Setup base d q k pos s) (hk : k < 5)
    (reg : Saved s t) (pc : t.pc = base + BitVec.ofNat 64 next)
    (path : Replay (program base) s ev t) (cost : ev.length ≤ n)
    (outside : ∀ p, 32 ≤ (p - (s.reg 2 + BitVec.ofNat 64 (fixedOffset k))).toNat →
      t.mem.cells p = s.mem.cells p)
    (val : (readLimbs t.mem (s.reg 2 + BitVec.ofNat 64 (fixedOffset k))).value = fixedValue k)
    (xy : k+1 = 3 → t.reg 6 = (base + 6280#64)) :
    Walk base s ev t n ∧ Setup base d q (k+1) next t := by
  obtain ⟨lo,fit,sep⟩ := fixed_fit hk
  have w := slot_update h.context.point.mul.window.toSpace fit outside
  refine ⟨⟨path,reg.stack,reg.output,w.outside,cost⟩,
    ⟨h.step reg w.outside path,pc,reg.flag.trans h.zero,?_⟩,?_,xy⟩
  · rw [reg.stack]
    refine ⟨w.point 0 (by decide) (by omega) h.progress.peer,?_,?_,?_⟩
    · intro j;rw [w.word 544 (by decide) (by omega),h.progress.first j]
    · intro j;rw [w.word 576 (by decide) (by omega),h.progress.second j]
    · intro j;rw [w.word 608 (by decide) (by omega),h.progress.hash j]
  · rw [reg.stack]
    exact h.filled.next hk w val

theorem Setup.accept (h : Setup base d q 5 1478 s)
    (valid : (0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2) :
    Accepted base s d.e d.r d.z q := by
  have ord : 0 < order := by decide +kernel
  have rr := h.progress.first (by decide)
  refine ⟨⟨⟨h.context,h.pc,?_⟩,h.filled.generator,h.progress.peer,rr⟩,
    valid.1,valid.2⟩
  exact ScalarState.initial rr (h.progress.second (by decide)) (h.progress.hash (by decide))
    (h.filled 0 (by decide)) (h.filled 1 (by decide)) valid.1.2 (by omega) (Nat.mod_lt _ ord)

end Crypto.Secp256k1.Verify.RISCV64
