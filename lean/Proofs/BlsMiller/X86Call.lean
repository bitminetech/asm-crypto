import Proofs.BlsMiller.X86Resources
import Proofs.BlsMillerDouble.X86Prepare
import Proofs.BlsMillerAdd.X86Prepare

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
namespace Crypto.BlsMiller.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event savedReg)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Add.X86_64 (CanRead CanWrite)
open Crypto.BlsMillerDouble.X86_64 (unary second)

variable [FeatureProfile]

structure Call (k : Bool) (start : Cpu) (a : Authority) (l : Layout) (own : Nat)
    (s : Cpu) (t : Stage) : Prop where
  ctx : Context k start a l own s
  ports : Ports l t
  operands : Operands l t (byteView s.mem)
  leftRead : t.left.bank ≠ .line
  rightRead : t.right.bank ≠ .line
  canAdd : t.op = .add → k = false
  pc : s.rip = (anchor k start t.op).rip
  live : s.ms = none
  stack : s.regs.get .rsp = l.work - 8#64
  link : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  first : s.regs.get .rdi = (l.slot t.left).base
  secondArg : s.regs.get .rsi = second l t
  output : s.regs.get (if unary t.op then .rsi else .rdx) = (l.slot t.out).base

structure Returns (k : Bool) (start : Cpu) (a : Authority) (l : Layout) (s : Cpu) (t : Stage)
    (es : List Event) (out : Cpu) : Prop where
  path : Path k start a s es out
  effect : StageEffect l t (byteView s.mem) (byteView out.mem)
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)

variable {k : Bool} {start s out : Cpu} {a : Authority} {l : Layout} {own n : Nat} {t : Stage}
  {es : List Event}

theorem Call.frame (c : Call k start a l own s t) (n : Nat) :
    (⟨s.regs.get .rsp - BitVec.ofNat 64 n,n⟩ : Region) = below l n 8 := by
  rw [c.stack]
  rfl

theorem Call.link_region (c : Call k start a l own s t) :
    (⟨s.regs.get .rsp,8⟩ : Region) = below l 8 0 := by
  rw [c.stack]
  change _ = Region.mk (l.work - 0#64 - 8#64) 8
  rw [BitVec.sub_zero]

theorem Call.stack_aligned (c : Call k start a l own s t) :
    (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [c.stack,BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,
    c.ctx.bounds.aligned.work]
  decide

theorem Call.fits (c : Call k start a l own s t) (small : n ≤ 312) :
    n + 8 ≤ l.spill.bytes :=
  Nat.le_trans (Nat.add_le_add_right small 8) c.ctx.bounds.room

theorem Call.link_fits (c : Call k start a l own s t) : 8 + 0 ≤ l.spill.bytes :=
  Nat.le_trans (by decide : 8 + 0 ≤ 320) c.ctx.bounds.room

theorem Call.stack_rights (c : Call k start a l own s t) (small : n ≤ 312) (pos : 0 < n) :
    CanRead (below l n 8) a ∧ CanWrite (below l n 8) a :=
  c.ctx.memory.below (c.fits small) pos

theorem Call.read_link (c : Call k start a l own s t) : CanRead (below l 8 0) a :=
  (c.ctx.memory.below c.link_fits (by decide)).1

theorem Call.fixed (c : Call k start a l own s t) {r : Region} (keep : Fixed l own r) :
    (l.slot t.out).Disjoint r :=
  c.ctx.bounds.space.output_fixed c.ports.output c.ports.writable keep

theorem Call.output_link (c : Call k start a l own s t) :
    (l.slot t.out).Disjoint (below l 8 0) :=
  fun p h => c.ctx.bounds.space.below_slot c.link_fits (by decide) c.ports.output p ⟨h.2,h.1⟩

theorem Returns.advance (r : Returns k start a l s t es out)
    (prev : Context k start a l own s) : Context k start a l own out := by
  have space := prev.bounds.space
  apply prev.advance
  intro p no
  exact r.effect.frame p
    (fun h => no (.inr (.inr (space.toGeometry.spill_inside space.toExtents p h))))
    (fun h => no (space.owned_slot r.effect.fits r.effect.writable p h))

#print axioms Call.frame
#print axioms Call.link_region
#print axioms Call.stack_aligned
#print axioms Call.fits
#print axioms Call.link_fits
#print axioms Call.stack_rights
#print axioms Call.read_link
#print axioms Call.fixed
#print axioms Call.output_link
#print axioms Returns.advance

end Crypto.BlsMiller.X86_64
