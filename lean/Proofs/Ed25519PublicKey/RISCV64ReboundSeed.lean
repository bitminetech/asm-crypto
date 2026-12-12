import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

import Proofs.Ed25519PublicKey.RISCV64ReboundGrants
import Proofs.SHA512Blocks.RISCV64OrdinarySeed

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult)
open Crypto.SHA512Blocks.RISCV64.Caller (Invocation)
open Crypto.SHA512Blocks.RISCV64.Caller.Seed (descriptor)

structure ReboundSeedCall (base : Addr) (s : CPU) (seed : Vector UInt8 32) (scope : BorrowScope) where
  sha : Invocation base
  input : sha.cpu = s
  encoded : sha.message = descriptor seed
  grants : PhysicalGrants sha.view.mem s.mem
  footprint : ∀ p, (Crypto.SHA512Blocks.RISCV64.Caller.callMemory base sha.cpu sha.extent).scope.protected p →
    scope.protected p

private theorem viewValues {base : Addr} {s : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (call : ReboundSeedCall base s seed scope) : SameNativeValues call.sha.view s := by
  apply Eq.mp (congrArg (SameNativeValues call.sha.view) call.input)
  exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem regValues {s t : CPU} (same : SameNativeValues s t) (r : Reg) :
    s.reg r = t.reg r := congrArg (fun regs => (CPU.mk 0#64 regs s.mem).reg r) same.registers

structure PhysicalSeedResult (s out : CPU) (seed : Vector UInt8 32) : Prop where
  bytes : ∀ i : Fin 64, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec
  abi : CallABIResult s out
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r

private theorem liftSeedResult {s t beforeOut physicalOut : CPU} {seed : Vector UInt8 32}
    (before : SameNativeValues s t) (after : SameNativeValues beforeOut physicalOut)
    (data : Crypto.SHA512Blocks.RISCV64.Caller.Seed.Result s beforeOut seed) :
    PhysicalSeedResult t physicalOut seed := by
  constructor
  · intro i
    rw [← regValues before 11#5, ← after.bytes]
    exact data.digest i
  · exact ⟨(regValues after 2#5).symm.trans (data.abi.stack.trans (regValues before 2#5)),
      after.pc.symm.trans (data.abi.returns.trans (regValues before 1#5)),
      (regValues after 10#5).symm.trans data.abi.status,
      fun i => (regValues after _).symm.trans ((data.abi.saved i).trans (regValues before _))⟩
  · intro r platform
    exact (regValues after r).symm.trans ((data.platform r platform).trans (regValues before r))

structure FramedPhysicalSeedResult {base : Addr} {s : CPU} {seed : Vector UInt8 32}
    {scope : BorrowScope} (call : ReboundSeedCall base s seed scope) (out : CPU) : Prop where
  native : PhysicalSeedResult s out seed
  frame : ∀ p, ¬ (Crypto.SHA512Blocks.RISCV64.Caller.callMemory base call.sha.cpu call.sha.extent).scope.exclusive p →
    out.mem.read8 p = s.mem.read8 p

private theorem liftPhysicalFrame {base : Addr} {s : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (call : ReboundSeedCall base s seed scope) {logical actual : CPU} {events}
    (path : BorrowedSailTrace
      (Crypto.SHA512Blocks.RISCV64.Caller.callMemory base call.sha.cpu call.sha.extent).scope.protected
      call.sha.view events logical) (values : SameNativeValues logical actual) :
    ∀ p, ¬ (Crypto.SHA512Blocks.RISCV64.Caller.callMemory base call.sha.cpu call.sha.extent).scope.exclusive p →
      actual.mem.read8 p = s.mem.read8 p := by
  intro p outside
  have readOnly : ((call.sha.view.mem.perm p).w && !(call.sha.view.mem.perm p).x) = false := by
    cases allowed : ((call.sha.view.mem.perm p).w && !(call.sha.view.mem.perm p).x) with
    | false => rfl
    | true => exact False.elim (outside (Crypto.Keccak256.write_bound allowed))
  exact (values.bytes p).symm.trans
    ((Crypto.ARM64.Imported.read8_of_cell p (path.keepsUnwritable p readOnly)).trans ((viewValues call).bytes p))

set_option maxRecDepth 8192 in
theorem reboundSeed_matched {base : Addr} {s t : CPU} {seedS seedT : Vector UInt8 32} {borrow : BorrowScope}
    (a : ReboundSeedCall base s seedS borrow) (b : ReboundSeedCall base t seedT borrow)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5)
    (output : s.reg 11#5 = t.reg 11#5) :
    ∃ events outS outT, BorrowedSailTrace borrow.protected s events outS ∧
      BorrowedSailTrace borrow.protected t events outT ∧
      FramedPhysicalSeedResult a outS ∧ FramedPhysicalSeedResult b outT ∧ events.length ≤ 44976 := by
  have sameA := viewValues a
  have sameB := viewValues b
  have equal (r : Reg) (h : s.reg r = t.reg r) : a.sha.view.reg r = b.sha.view.reg r :=
    (regValues sameA r).trans (h.trans (regValues sameB r).symm)
  obtain ⟨events, resultS, resultT, shaS, shaT, dataS, dataT, count⟩ :=
    Crypto.SHA512Blocks.RISCV64.Caller.Seed.matched a.sha b.sha seedS seedT a.encoded b.encoded
      (equal 2#5 stack) (equal 10#5 input) (equal 11#5 output)
  obtain ⟨outS, stepS, valuesS⟩ := shaS.physical sameA a.grants a.footprint
  obtain ⟨outT, stepT, valuesT⟩ := shaT.physical sameB b.grants b.footprint
  exact ⟨events, outS, outT, stepS, stepT, ⟨liftSeedResult sameA valuesS dataS, liftPhysicalFrame a shaS valuesS⟩,
    ⟨liftSeedResult sameB valuesT dataT, liftPhysicalFrame b shaT valuesT⟩, count⟩

end Crypto.Ed25519.PublicKey.RISCV64
