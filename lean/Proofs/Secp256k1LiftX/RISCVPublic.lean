import Proofs.Secp256k1LiftX.RISCVChain
import Proofs.Secp256k1PointAdd.RISCVTrace

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsFp6Mul.RISCV64 (view_pc view_register)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.RISCV64 (Reg reg_zero)
open Crypto.X25519.Invert.RISCV64 (observations projectAll public_fragment)

structure SameSite (u w : CPU) : Prop where
  pc : u.pc = w.pc
  stack : u.reg 2 = w.reg 2
  output : u.reg 9 = w.reg 9
  pool : u.reg 27 = w.reg 27

structure SameChild (v z : CPU) : Prop where
  pc : v.pc = z.pc
  stack : v.reg 2 = z.reg 2
  left : v.reg 10 = z.reg 10
  right : v.reg 11 = z.reg 11
  table : v.reg 12 = z.reg 12
  result : v.reg 13 = z.reg 13
  link : v.reg 1 = z.reg 1

theorem same_site {base : BitVec 64} {i : CallIndex} {s t u v w z : CPU}
    (same : work s = work t)
    (a : Registers base s u) (b : Registers base t w)
    (pa : u.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (pb : w.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (ea : EnteredCall i base u v) (eb : EnteredCall i base w z) :
    SameSite u w ∧ SameChild v z := by
  have sp : u.reg 2 = w.reg 2 :=
    a.stack.trans ((congrArg (fun d => d.locals.base) same).trans b.stack.symm)
  have result : u.reg 9 = w.reg 9 :=
    a.output.trans ((congrArg (fun d => d.point.base) same).trans b.output.symm)
  have x := a.addresses i pa ea
  have y := b.addresses i pb eb
  have operand (o : Operand) : (storage base s).operand o = (storage base t).operand o := by
    cases o <;> simp only [Storage.operand,storage,same]
  exact ⟨⟨pa.trans pb.symm,sp,result,a.pool.trans b.pool.symm⟩,
    ea.pc.trans eb.pc.symm, ea.stack.trans (sp.trans eb.stack.symm),
    x.left.trans (by rw [same,y.left]), x.right.trans (by rw [operand,y.right]),
    x.table.trans y.table.symm, x.result.trans (by rw [same,y.result]), ea.link.trans eb.link.symm⟩

theorem SameChild.power {base : BitVec 64} {v z : CPU} (same : SameChild v z)
    (c d : Crypto.Secp256k1.ModPow.RISCV64.Invocation (powerBase base))
    (ca : c.cpu = powerView base v) (cb : d.cpu = powerView base z)
    (ea : Crypto.Secp256k1.ModPow.RISCV64.initialExponent c.cpu = LiftX.exponent)
    (eb : Crypto.Secp256k1.ModPow.RISCV64.initialExponent d.cpu = LiftX.exponent) : c.trace = d.trace := by
  apply Crypto.Secp256k1.ModPow.RISCV64.Invocation.public_trace
  refine ⟨⟨?_, ?_⟩, ea.trans eb.symm, ?_⟩
  · simpa only [ca, cb, powerView, view_pc] using same.pc
  · intro r member
    simp only [Crypto.Secp256k1.ModPow.RISCV64.entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [reg_zero, reg_zero]
    · simpa only [ca, cb, powerView, view_register] using same.stack
    · simpa only [ca, cb, powerView, view_register] using same.left
    · simpa only [ca, cb, powerView, view_register] using same.right
    · simpa only [ca, cb, powerView, view_register] using same.table
    · simpa only [ca, cb, powerView, view_register] using same.result
  · simpa only [ca, cb, powerView, view_register] using same.link

theorem SameSite.entry {s t : CPU} (same : SameSite s t) (i : CallIndex) :
    entryTrace i s = entryTrace i t := by
  have initial : PublicFlow [0,2,9,27] s t := by
    refine ⟨same.pc, ?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    exacts [(reg_zero s).trans (reg_zero t).symm,same.stack,same.output,same.pool]
  have all : ∀ j : CallIndex, ((projectAll (setupOps j)).bind
      fun decoded => publicPath decoded [0,2,9,27]).isSome = true := by decide +kernel
  obtain ⟨_,checked⟩ := Option.isSome_iff_exists.mp (all i)
  exact (public_fragment initial checked).1

end Crypto.Secp256k1.LiftX.RISCV64
