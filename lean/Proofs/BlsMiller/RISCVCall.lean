import Proofs.BlsMiller.RISCVResources
import Proofs.BlsMillerDouble.RISCVPrepare
import Proofs.BlsMillerAdd.RISCVPrepare

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 3600000
namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsMillerDouble.RISCV64 (unary second)

structure Call (k : Bool) (start : CPU) (l : Layout) (own : Nat) (s : CPU) (t : Stage) : Prop where
  ctx : Context k start l own s
  ports : Ports l t
  operands : Operands l t s.mem
  leftRead : t.left.bank ≠ .line
  rightRead : t.right.bank ≠ .line
  canAdd : t.op = .add → k = false
  pc : s.pc = (anchor k start t.op).pc
  stack : s.reg 2 = l.work
  link : (s.reg 1).toNat % 2 = 0
  first : s.reg 10 = (l.slot t.left).base
  secondArg : s.reg 11 = second l t
  output : s.reg (if unary t.op then 11 else 12) = (l.slot t.out).base

def Returns (k : Bool) (start : CPU) (l : Layout) (s : CPU) (t : Stage) (trace : List (List Access)) : Prop :=
  ∃ out, Path k start s trace out ∧ StageEffect l t s.mem out.mem ∧
    out.pc = s.reg 1 ∧ out.reg 2 = l.work ∧
    (∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register) ∧
    (out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4)

variable {k : Bool} {start s : CPU} {l : Layout} {own n : Nat} {t : Stage}

theorem Call.left (c : Call k start l own s t) : ReadWindow (l.slot t.left) s.mem :=
  read_window (Layout.slot_valid c.ctx.bounds.space.valid c.ports.left)
    (c.ctx.bounds.aligned.slot _) (c.ctx.memory.read_slot c.ports.left c.leftRead)

theorem Call.right (c : Call k start l own s t) : ReadWindow (l.slot t.right) s.mem :=
  read_window (Layout.slot_valid c.ctx.bounds.space.valid c.ports.right)
    (c.ctx.bounds.aligned.slot _) (c.ctx.memory.read_slot c.ports.right c.rightRead)

theorem Call.result (c : Call k start l own s t) : WriteWindow (l.slot t.out) s.mem :=
  write_window (Layout.slot_valid c.ctx.bounds.space.valid c.ports.output)
    (c.ctx.bounds.aligned.slot _) (c.ctx.memory.write_slot c.ports.output c.ports.writable)

theorem Call.frame (c : Call k start l own s t) (n : Nat) :
    (⟨s.reg 2 - BitVec.ofNat 64 n,n⟩ : Region) = below l n 0 := by
  rw [c.stack]
  change (⟨l.work - BitVec.ofNat 64 n,n⟩ : Region) = ⟨l.work - 0#64 - BitVec.ofNat 64 n,n⟩
  rw [BitVec.sub_zero]

theorem Call.fits (c : Call k start l own s t) (small : n ≤ 384) :
    n + 0 ≤ l.spill.bytes := Nat.le_trans small c.ctx.bounds.room

theorem Call.frameAligned (c : Call k start l own s t) (size : n % 8 = 0) :
    (below l n 0).base.toNat % 8 = 0 := by
  have h := c.ctx.bounds.aligned.work
  change (l.work - 0#64 - BitVec.ofNat 64 n).toNat % 8 = 0
  simp only [BitVec.sub_zero,BitVec.toNat_sub,BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  have rem : (n % 2^64) % 8 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), size]
  have bound : n % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  omega

theorem Call.frameRights (c : Call k start l own s t) (small : n ≤ 384) (pos : 0 < n)
    (size : n % 8 = 0) :
    ReadWindow (below l n 0) s.mem ∧ WriteWindow (below l n 0) s.mem := by
  have valid := c.ctx.bounds.space.below_valid (c.fits small) pos
  have grant := c.ctx.memory.below (c.fits small) pos
  exact ⟨read_window valid (c.frameAligned size) grant.1,write_window valid (c.frameAligned size) grant.2⟩

theorem Call.outSep (c : Call k start l own s t) {r : Region} (h : Fixed l own r) :
    (l.slot t.out).Disjoint r := c.ctx.bounds.space.output_fixed c.ports.output c.ports.writable h

#print axioms Call.left
#print axioms Call.right
#print axioms Call.result
#print axioms Call.frame
#print axioms Call.fits
#print axioms Call.frameAligned
#print axioms Call.frameRights
#print axioms Call.outSep

end Crypto.BlsMiller.RISCV64
