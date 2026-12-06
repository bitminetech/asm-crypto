import Proofs.Ed25519ScalarReduce.X86UpperEntry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (savedBase)

abbrev upperEntry (base : Val) (s : Cpu) := Site.upperProduct.called base (beforeUpper base s)

theorem UpperArguments.same_stack {base : Val} {call : Invocation base} (args : UpperArguments base call.cpu) :
    (upperEntry base call.cpu).regs.get .rsp = (lowerEntry base call.cpu).regs.get .rsp := by
  change (Site.upperProduct.called base (beforeUpper base call.cpu)).regs.get .rsp =
    (Site.lowerProduct.called base (beforeFirst call.cpu)).regs.get .rsp
  rw [(Site.upperProduct.call_state base (beforeUpper base call.cpu)).1,
    (Site.lowerProduct.call_state base (beforeFirst call.cpu)).1, args.stack, call.first_arguments.2.1]

theorem Invocation.upper_geometry {base : Val} (call : Invocation base) (args : UpperArguments base call.cpu) :
    ProductGeometry base call.cpu (upperEntry base call.cpu) 88 104 152 := by
  let s := beforeUpper base call.cpu
  let child := upperEntry base call.cpu
  have state := Site.upperProduct.call_state base s
  have lower := call.lower_geometry
  have stack := args.same_stack (call := call)
  have snap : (snapshotRegion call.cpu).base = (scratchRegion call.cpu).base + 56#64 := by
    change call.cpu.regs.get .rsp - 184#64 = call.cpu.regs.get .rsp - 240#64 + 56#64
    bv_omega
  constructor
  · exact (congrArg (fun p : Val => (⟨p - 48#64, 48⟩ : Region)) stack).trans lower.scratch
  · exact (congrArg (fun p : Val => (⟨p - 48#64, 56⟩ : Region)) stack).trans lower.stack
  · exact (congrArg (fun p : Val => (⟨p, 8⟩ : Region)) stack).trans lower.link
  · unfold ScalarMul.X86_64.leftRegion regionSlice
    rw [state.2.1 .rdi (by decide), args.left, snap]
    congr 1
    bv_omega
  · unfold ScalarMul.X86_64.rightRegion regionSlice
    rw [state.2.1 .rsi (by decide), args.right]
  · unfold ScalarMul.X86_64.tableRegion
    rw [state.2.1 .rdx (by decide), args.table]
    rfl
  · unfold ScalarMul.X86_64.resultRegion regionSlice
    rw [state.2.1 .rcx (by decide), args.result, snap]
    congr 1
    bv_omega

private theorem aligned_add_32 (p : Val) (aligned : p.toNat % 8 = 0) : (p + 32#64).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, aligned]
  decide +kernel

theorem Invocation.upper_alignment {base : Val} (call : Invocation base) (args : UpperArguments base call.cpu) :
    let s := upperEntry base call.cpu
    (s.regs.get .rsp).toNat % 16 = 8 ∧
    (ScalarMul.X86_64.leftRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.rightRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.resultRegion s).base.toNat % 8 = 0 ∧
    (ScalarMul.X86_64.tableRegion s).base.toNat % 8 = 0 := by
  let s := upperEntry base call.cpu
  let t := lowerEntry base call.cpu
  have lower := call.lower_geometry
  have upper := call.upper_geometry args
  have aligned := call.lower_alignment
  refine ⟨?_, ?_, ?_, ?_, upper.table ▸ call.poolAligned⟩
  · exact (congrArg (fun p : Val => p.toNat % 16) (args.same_stack (call := call))).trans aligned.1
  · have shift : (ScalarMul.X86_64.leftRegion s).base = (ScalarMul.X86_64.leftRegion t).base + 32#64 := by
      rw [upper.left, lower.left]
      change (scratchRegion call.cpu).base + 88#64 = (scratchRegion call.cpu).base + 56#64 + 32#64
      bv_omega
    exact (congrArg (fun p : Val => p.toNat % 8) shift).trans (aligned_add_32 _ aligned.2.1)
  · have shift : (ScalarMul.X86_64.rightRegion s).base = (ScalarMul.X86_64.rightRegion t).base + 32#64 := by
      rw [upper.right, lower.right]
      change (poolRegion base).base + 104#64 = (poolRegion base).base + 72#64 + 32#64
      bv_omega
    exact (congrArg (fun p : Val => p.toNat % 8) shift).trans (aligned_add_32 _ aligned.2.2.1)
  · have shift : (ScalarMul.X86_64.resultRegion s).base = (ScalarMul.X86_64.resultRegion t).base + 32#64 := by
      rw [upper.result, lower.result]
      change (scratchRegion call.cpu).base + 152#64 = (scratchRegion call.cpu).base + 120#64 + 32#64
      bv_omega
    exact (congrArg (fun p : Val => p.toNat % 8) shift).trans (aligned_add_32 _ aligned.2.2.2.1)

end Crypto.Ed25519.ScalarReduce.X86_64
