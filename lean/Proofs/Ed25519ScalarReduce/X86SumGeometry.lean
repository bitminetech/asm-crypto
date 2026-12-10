import Proofs.Ed25519ScalarReduce.X86SumEntry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

abbrev sumEntry (base : Val) (s : Cpu) := Site.sum.called base (beforeSum base s)

structure SumGeometry (base : Val) (cpu child : Cpu) : Prop where
  result : Crypto.Ed25519.ScalarAdd.X86_64.resultRegion child = regionSlice (scratchRegion cpu) 56 32
  left : Crypto.Ed25519.ScalarAdd.X86_64.leftRegion child = regionSlice (scratchRegion cpu) 120 32
  right : Crypto.Ed25519.ScalarAdd.X86_64.rightRegion child = regionSlice (scratchRegion cpu) 152 32
  table : Crypto.Ed25519.ScalarAdd.X86_64.modulusRegion 136 child = poolRegion base
  link : Crypto.Ed25519.ScalarAdd.X86_64.linkRegion child = regionSlice (scratchRegion cpu) 48 8

theorem Invocation.sum_geometry {base : Val} (call : Invocation base) (args : SumArguments base call.cpu) :
    SumGeometry base call.cpu (sumEntry base call.cpu) := by
  let pre := beforeSum base call.cpu
  have step := Site.sum.call_state base pre
  have snap : (snapshotRegion call.cpu).base = (scratchRegion call.cpu).base + 56#64 := by
    change call.cpu.regs.get .rsp - 184#64 = call.cpu.regs.get .rsp - 240#64 + 56#64
    bv_omega
  constructor
  · unfold Crypto.Ed25519.ScalarAdd.X86_64.resultRegion regionSlice
    rw [step.2.1 .rcx (by decide), args.result, snap]
  · unfold Crypto.Ed25519.ScalarAdd.X86_64.leftRegion regionSlice
    rw [step.2.1 .rdi (by decide), args.left, snap]
    congr 1
    bv_omega
  · unfold Crypto.Ed25519.ScalarAdd.X86_64.rightRegion regionSlice
    rw [step.2.1 .rsi (by decide), args.right, snap]
    congr 1
    bv_omega
  · unfold Crypto.Ed25519.ScalarAdd.X86_64.modulusRegion
    rw [step.2.1 .rdx (by decide), args.table]
    rfl
  · unfold Crypto.Ed25519.ScalarAdd.X86_64.linkRegion regionSlice
    rw [step.1, args.stack, snap]
    congr 1
    bv_omega

theorem Invocation.sum_alignment {base : Val} (call : Invocation base) (args : SumArguments base call.cpu) :
    let s := sumEntry base call.cpu
    (s.regs.get .rsp).toNat % 16 = 8 ∧ (s.regs.get .rdi).toNat % 8 = 0 ∧
    (s.regs.get .rsi).toNat % 8 = 0 ∧ (s.regs.get .rdx).toNat % 8 = 0 ∧ (s.regs.get .rcx).toNat % 8 = 0 := by
  let s := sumEntry base call.cpu
  let lower := lowerEntry base call.cpu
  let pre := beforeSum base call.cpu
  have step := Site.sum.call_state base pre
  have initial := call.lower_alignment
  have sp : s.regs.get .rsp = lower.regs.get .rsp := by
    change (Site.sum.called base pre).regs.get .rsp = (Site.lowerProduct.called base (beforeFirst call.cpu)).regs.get .rsp
    rw [step.1, args.stack, (Site.lowerProduct.call_state base (beforeFirst call.cpu)).1, call.first_arguments.2.1]
  have localAlign : (snapshotRegion call.cpu).base.toNat % 8 = 0 := by
    have stored : (ScalarMul.X86_64.leftRegion lower).base = (snapshotRegion call.cpu).base := by
      rw [call.lower_geometry.left, snapshot_slice]
      rfl
    exact (congrArg (fun p : Val => p.toNat % 8) stored).symm.trans initial.2.1
  have plus (a : Val) (i : Nat) (aligned : a.toNat % 8 = 0) (off : i % 8 = 0) :
      (a + BitVec.ofNat 64 i).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod,
      BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), aligned, off]
  exact ⟨(congrArg (fun p : Val => p.toNat % 16) sp).trans initial.1,
    (congrArg (fun p : Val => p.toNat % 8) ((step.2.1 .rdi (by decide)).trans args.left)).trans
      (plus _ 64 localAlign (by decide)),
    (congrArg (fun p : Val => p.toNat % 8) ((step.2.1 .rsi (by decide)).trans args.right)).trans
      (plus _ 96 localAlign (by decide)),
    (congrArg (fun p : Val => p.toNat % 8) ((step.2.1 .rdx (by decide)).trans args.table)).trans call.poolAligned,
    (congrArg (fun p : Val => p.toNat % 8) ((step.2.1 .rcx (by decide)).trans args.result)).trans localAlign⟩

end Crypto.Ed25519.ScalarReduce.X86_64
