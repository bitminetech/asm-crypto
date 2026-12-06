import Proofs.Ed25519ScalarReduce.X86FinalEntry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)

structure FinalGeometry (base : Val) (cpu child : Cpu) : Prop where
  scratch : ScalarMul.X86_64.scratchRegion child = regionSlice (scratchRegion cpu) 0 48
  stack : ScalarMul.X86_64.stackRegion child = regionSlice (scratchRegion cpu) 0 56
  link : ScalarMul.X86_64.linkRegion child = regionSlice (scratchRegion cpu) 48 8
  left : ScalarMul.X86_64.leftRegion child = regionSlice (scratchRegion cpu) 56 32
  right : ScalarMul.X86_64.rightRegion child = regionSlice (scratchRegion cpu) 88 32
  table : ScalarMul.X86_64.tableRegion child = poolRegion base
  result : ScalarMul.X86_64.resultRegion child = outputRegion cpu

theorem Invocation.final_geometry {base : Val} (call : Invocation base) (args : FinalArguments base call.cpu) :
    FinalGeometry base call.cpu (finalEntry base call.cpu) := by
  let pre := beforeFinal base call.cpu
  have native := Site.standardProduct.call_state base pre
  have low := call.lower_geometry
  have sp : (finalEntry base call.cpu).regs.get .rsp = (lowerEntry base call.cpu).regs.get .rsp := by
    change (Site.standardProduct.called base pre).regs.get .rsp =
      (Site.lowerProduct.called base (beforeFirst call.cpu)).regs.get .rsp
    rw [native.1, (Site.lowerProduct.call_state base (beforeFirst call.cpu)).1, args.stack, call.first_arguments.2.1]
  have loc : (snapshotRegion call.cpu).base = (scratchRegion call.cpu).base + 56#64 := by
    change call.cpu.regs.get .rsp - 184#64 = call.cpu.regs.get .rsp - 240#64 + 56#64
    bv_omega
  constructor
  · exact (congrArg (fun p : Val => (⟨p - 48#64, 48⟩ : Region)) sp).trans low.scratch
  · exact (congrArg (fun p : Val => (⟨p - 48#64, 56⟩ : Region)) sp).trans low.stack
  · exact (congrArg (fun p : Val => (⟨p, 8⟩ : Region)) sp).trans low.link
  · unfold ScalarMul.X86_64.leftRegion regionSlice
    rw [native.2.1 .rdi (by decide), args.left, loc]
  · unfold ScalarMul.X86_64.rightRegion regionSlice
    rw [native.2.1 .rsi (by decide), args.right, loc]
    have point : (scratchRegion call.cpu).base + 56#64 + 32#64 =
        (scratchRegion call.cpu).base + BitVec.ofNat 64 88 := by bv_omega
    exact congrArg (fun p : Val => (⟨p, 32⟩ : Region)) point
  · unfold ScalarMul.X86_64.tableRegion
    rw [native.2.1 .rdx (by decide), args.table]
    rfl
  · unfold ScalarMul.X86_64.resultRegion outputRegion
    rw [native.2.1 .rcx (by decide), args.result]

theorem Invocation.final_alignment {base : Val} (call : Invocation base) (args : FinalArguments base call.cpu) :
    let s := finalEntry base call.cpu
    (s.regs.get .rsp).toNat % 16 = 8 ∧
    (ScalarMul.X86_64.leftRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.rightRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.resultRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.tableRegion s).base.toNat % 8 = 0 := by
  let s := finalEntry base call.cpu
  let t := lowerEntry base call.cpu
  have low := call.lower_geometry
  have high := call.final_geometry args
  have aligned := call.lower_alignment
  have rsp : s.regs.get .rsp = t.regs.get .rsp := by
    change (finalEntry base call.cpu).regs.get .rsp = (lowerEntry base call.cpu).regs.get .rsp
    rw [(Site.standardProduct.call_state base (beforeFinal base call.cpu)).1,
      (Site.lowerProduct.call_state base (beforeFirst call.cpu)).1, args.stack, call.first_arguments.2.1]
  have left : (ScalarMul.X86_64.leftRegion s).base = (ScalarMul.X86_64.leftRegion t).base := by
    rw [high.left, low.left]
  have right : (ScalarMul.X86_64.rightRegion s).base = (ScalarMul.X86_64.leftRegion t).base + 32#64 := by
    rw [high.right, low.left]
    change (scratchRegion call.cpu).base + 88#64 = (scratchRegion call.cpu).base + 56#64 + 32#64
    bv_omega
  refine ⟨(congrArg (fun p : Val => p.toNat % 16) rsp).trans aligned.1, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (fun p : Val => p.toNat % 8) left).trans aligned.2.1
  · rw [right, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, aligned.2.1]
    decide +kernel
  · exact (congrArg (fun r : Region => r.base.toNat % 8) high.result).trans call.outputAligned
  · exact (congrArg (fun r : Region => r.base.toNat % 8) high.table).trans call.poolAligned

end Crypto.Ed25519.ScalarReduce.X86_64
