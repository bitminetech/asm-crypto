import Proofs.BlsFpToBytes.RISCVStandardGrants

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall
open Crypto.BlsFpToBytes.Standard

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op Replay execute checkFragment fragment_replay)
open Crypto.Kzg.FrCanonical.RISCV64 (keep_image)
open Crypto.BlsFpNeg (Words)

structure Path {base : Addr} (c : Invocation base) (entry first mul last tail : List (List Access)) : Prop where
  start : Replay riscvInstructions base c.cpu transfer entry (called c.cpu)
  child : Crypto.BlsFpCanonical.RISCV64.StandardCall.Path c.child first mul last
  exit : Replay riscvInstructions base (childFinish c) afterCall tail (finished c)
  product : ∃ w : Words, Product c w
  result : ChildResult c

private theorem prefix_checked : checkFragment riscvInstructions 0 transfer = true := by decide +kernel
set_option maxRecDepth 18000 in
private theorem suffix_checked : checkFragment riscvInstructions 38 afterCall = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem Invocation.native_path {base : Addr} (c : Invocation base) : ∃ a b d e f, Path c a b d e f := by
  have firstPC : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨entry, start⟩ := fragment_replay prefix_checked firstPC (c.images .wrapper) (c.code_grant .wrapper) c.before_grants
  rw [c.transfer_effect] at start
  obtain ⟨a, b, d, w, child, product, result⟩ := c.child_path
  obtain ⟨outerCode, outerGrant⟩ := keep_image start (c.images .wrapper) (c.code_grant .wrapper)
  obtain ⟨atFirst, grantFirst⟩ := keep_image child.wrapper outerCode outerGrant
  obtain ⟨atSecond, grantSecond⟩ := keep_image child.inner atFirst grantFirst
  obtain ⟨atLast, grantLast⟩ := keep_image child.tail atSecond grantSecond
  have pc : (childFinish c).pc = base + BitVec.ofNat 64 38 := (c.child_return result).1
  obtain ⟨tail, exit⟩ := fragment_replay suffix_checked pc atLast grantLast (c.after_grants result)
  exact ⟨entry, a, b, d, tail, ⟨start, child, exit, ⟨w, product⟩, result⟩⟩

theorem Path.fixed {base : Addr} {c : Invocation base} {a b d e f : List (List Access)}
    (path : Path c a b d e f) (r : Reg) (member : r ∈ ([3#5, 4#5] : List Reg)) :
    (finished c).reg r = c.cpu.reg r := by
  have closure {ops : List Op} (tested : ops.all (fun i => !(i.target == some r)) = true) :
      ∀ i ∈ ops, i.target ≠ some r := by
    intro op present
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp tested op present
  have start : ∀ r ∈ ([3#5,4#5] : List Reg), transfer.all (fun i => !(i.target == some r)) = true := by
    decide +kernel
  have exit : ∀ r ∈ ([3#5,4#5] : List Reg), afterCall.all (fun i => !(i.target == some r)) = true := by
    decide +kernel
  exact (path.exit.keeps_register r (closure (exit r member))).trans
    ((path.result.fixed r member).trans (path.start.keeps_register r (closure (start r member))))

set_option maxRecDepth 16000 in
theorem Path.statusCode {base : Addr} {c : Invocation base} {a b d e f : List (List Access)}
    (path : Path c a b d e f) : (finished c).reg 10#5 = 0 := by
  have checked : afterCall.all (fun i => !(i.target == some 10#5)) = true := by decide +kernel
  have keep : ∀ i ∈ afterCall, i.target ≠ some 10#5 := by
    intro i present
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp checked i present
  exact (path.exit.keeps_register 10#5 keep).trans path.result.statusCode

end Crypto.BlsFpToBytes.RISCV64.StandardCall
