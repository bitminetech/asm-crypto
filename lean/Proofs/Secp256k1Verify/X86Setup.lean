import Proofs.Secp256k1Verify.Filled
import Proofs.Secp256k1Verify.X86LiteralAccess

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

structure Setup (base : BitVec 64) (a : Authority) (d : Request) (q : PointMul.Point) (k pos : Nat) (s : Cpu) : Prop extends
    Scan base a d q 3 pos s where
  filled : Filled (byteView s.mem) (s.regs.get .rsp) k
  xy : k = 3 → s.regs.get .rdx = (base + 6296#64)

variable {base a b d} {s t : Cpu} {q : PointMul.Point} {k pos next n ev}

theorem Setup.place (h : Setup base a d q k pos s) (hk : k < 5)
    (reg : Saved s t) (pc : t.rip = base + BitVec.ofNat 64 next)
    (path : LinkedReplay (family base) a s ev t) (cost : ev.length ≤ n)
    (outside : ∀ p, 32 ≤ (p - (s.regs.get .rsp + BitVec.ofNat 64 (fixedOffset k))).toNat →
      (byteView t.mem).cells p = (byteView s.mem).cells p)
    (val : (readLimbs (byteView t.mem) (s.regs.get .rsp + BitVec.ofNat 64 (fixedOffset k))).value = fixedValue k)
    (xy : k+1 = 3 → t.regs.get .rdx = (base + 6296#64)) :
    Walk base a s ev t n ∧ Setup base a d q (k+1) next t := by
  obtain ⟨lo,fit,sep⟩ := fixed_fit hk
  have w := slot_update h.context.point.mul.window.toSpace fit outside
  refine ⟨⟨path,reg.stack,reg.output,w.outside,cost⟩,
    ⟨h.step reg w.outside,pc,reg.flag.trans h.zero,?_⟩,?_,xy⟩
  · rw [reg.stack]
    refine ⟨w.point 0 (by decide) (by omega) h.progress.peer,?_,?_,?_⟩
    · intro j;rw [w.word 544 (by decide) (by omega),h.progress.first j]
    · intro j;rw [w.word 576 (by decide) (by omega),h.progress.second j]
    · intro j;rw [w.word 608 (by decide) (by omega),h.progress.hash j]
  · rw [reg.stack]
    exact h.filled.next hk w val

theorem Setup.accept (h : Setup base a d q 5 631 s)
    (valid : (0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2) :
    Accepted base a s d.e d.r d.z q := by
  have ord : 0 < order := by decide +kernel
  have rr := h.progress.first (by decide)
  refine ⟨⟨⟨h.context,h.pc,h.live,?_⟩,h.filled.generator,h.progress.peer,rr⟩,
    valid.1,valid.2,h.zero⟩
  exact ScalarState.initial rr (h.progress.second (by decide)) (h.progress.hash (by decide))
    (h.filled 0 (by decide)) (h.filled 1 (by decide)) valid.1.2 (by omega) (Nat.mod_lt _ ord)

end Crypto.Secp256k1.Verify.X86_64
