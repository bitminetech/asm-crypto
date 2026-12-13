import Proofs.BlsPsi.RISCVCoordinateReplay
import Proofs.BlsPsi.RISCVNegChild
import Proofs.BlsPsi2.RISCVNegAdmission

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpNeg.RISCV64 (memoryWords)

def negInput (s : CPU) (y : Bool) : Region := regionSlice (frame s) (1696 + if y then 96 else 0) 48
def negOutput (s : CPU) : Region := regionSlice (frame s) 1888 48

private theorem source_room (y : Bool) : (1696 + if y then 96 else 0) + 48 ≤ 2048 := by cases y <;> decide

structure NegCoordinates {base : Addr} (c : Invocation base) (y : Bool) (t : CPU) : Prop where
  pc : t.pc = Child.negX.base base
  source : t.reg 10 = (negInput c.cpu y).base
  target : t.reg 11 = (negOutput c.cpu).base
  link : t.reg 1 = base + BitVec.ofNat 64 ((negSite y).site + 4)
  stack : t.reg 2 = c.cpu.reg 2-400#64

theorem neg_coordinates {base : Addr} {c : Invocation base} {s : CPU} (y : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (negOffset y)) (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    NegCoordinates c y (runDecoded (negPacket y) s) := by
  have a := negate_arguments s y
  have call := negate_at_child y pc
  refine ⟨call.pc.trans (by cases y <;> rfl),?_,?_,call.ret,(call.reg _ (by decide)).trans (a.2.2.2.2.trans sp)⟩
  · rw [call.reg _ (by decide),a.2.1,sp]
    cases y
    · change c.cpu.reg 2-400#64+0#64+48#64 = c.cpu.reg 2-2048#64+1696#64
      bv_omega
    · change c.cpu.reg 2-400#64+96#64+48#64 = c.cpu.reg 2-2048#64+1792#64
      bv_omega
  · rw [call.reg _ (by decide),a.1,sp]
    change c.cpu.reg 2-400#64+240#64 = c.cpu.reg 2-2048#64+1888#64
    bv_omega

theorem neg_admission {base : Addr} {c : Invocation base} {t : CPU} {y : Bool}
    (g : NegCoordinates c y t) (ctx : Context c t)
    (canonical : (memoryWords t (t.reg 10)).value < BlsFpNeg.modulus) :
    NegEntry (Child.negX.base base) t := by
  have srcValid : (negInput c.cpu y).Valid := regionSlice_valid _ _ _ (frame_valid c) (source_room y)
  have dstValid : (negOutput c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1888+48 ≤ 2048; decide)
  have poolBase : Neg.tableAddr t.pc = (negatePool base).base := by rw [g.pc]; rfl
  have sourceRead : ∀ p, (negInput c.cpu y).Contains p → t.mem.canRead p 1 = true :=
    fun p h => ctx.canRead p (c.readStack p (regionSlice_inside _ _ _ (frame_valid c) (source_room y) p h))
  have targetFrame : ∀ p, (negOutput c.cpu).Contains p → (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 1888+48 ≤ 2048; decide)
  have targetWrite : ∀ p, (negOutput c.cpu).Contains p → t.mem.canWrite p 1 = true :=
    fun p h => ctx.canWrite p (c.writeStack p (targetFrame p h))
  have poolRead : ∀ p, (negatePool base).Contains p → t.mem.canRead p 1 = true :=
    fun p h => ctx.canRead p (c.readConstants p (.inr (.inr (.inr (.inl h)))))
  have poolSame : ReadSame t.mem c.cpu.mem (negatePool base) :=
    fun p h => ctx.constant p (.inr (.inr (.inr (.inl h))))
  refine ⟨g.pc,ctx.mapped.loaded .negate,ctx.mapped.grants .negate,⟨?_,?_,?_⟩,?_,canonical,?_,?_,?_,?_⟩
  · rw [show t.reg 10#5 = _ from g.source]
    exact range_read srcValid (slice_aligned c _ (by cases y <;> decide) (by cases y <;> decide)) sourceRead
  · change ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
      (Crypto.RISCV64.Access.read (Neg.tableAddr t.pc + BitVec.ofNat 64 off) .double).permitted t.mem = true
    rw [poolBase]
    exact range_read c.negatePoolWindow.extent c.negatePoolWindow.aligned poolRead
  · rw [show t.reg 11#5 = _ from g.target]
    exact range_write dstValid (slice_aligned c 1888 (by decide) (by decide)) targetWrite
  · rw [poolBase]
    exact (poolSame.limbs c.negatePoolWindow.extent (by change 48 ≤ 48; decide)).trans c.negateModulus
  · rw [g.target]
    exact dstValid
  · rw [poolBase]
    exact c.negatePoolWindow.extent
  · rw [g.target,poolBase]
    exact fun p h => c.separated p (.inr (targetFrame p h.1)) (.inr (.inl (.inr (.inr (.inr (.inl h.2))))))
  · rw [g.link]
    have even : base.toNat % 2 = 0 := (c.mapped.grants .wrapper).align
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    cases y
    · change (base.toNat + 114) % 2 = 0
      omega
    · change (base.toNat + 160) % 2 = 0
      omega

end Crypto.BlsPsi.RISCV64
