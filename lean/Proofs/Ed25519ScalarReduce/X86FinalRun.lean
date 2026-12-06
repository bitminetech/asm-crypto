import Proofs.Ed25519ScalarReduce.X86FinalLiteral
import Proofs.Ed25519ScalarReduce.X86ProductValue

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul (referenceValue)
open Crypto.P256.ModMul.X86_64 (NativeResult readLimbs)
open Crypto.Ed25519.ScalarReduce.ARM64 (order_words)
open Crypto.X86_64 (Event)

def afterFinal (base : Val) (s : Cpu) : Cpu :=
  execute ScalarMul.X86_64.code (finalEntry base s)

structure FinalRun {base : Val} (call : Invocation base) (events : List Event) (answer : Words) : Prop where
  path : LinkedRun base call.authority call.cpu events (afterFinal base call.cpu)
  value : NativeResult (ScalarMul.X86_64.reordered (finalEntry base call.cpu)) (afterFinal base call.cpu) answer
  written : readLimbs (afterFinal base call.cpu).mem (outputRegion call.cpu).base = answer
  standard : answer.value =
    referenceValue order
      (readLimbs (finalEntry base call.cpu).mem (ScalarMul.X86_64.leftRegion (finalEntry base call.cpu)).base).value 1
  pc : (afterFinal base call.cpu).rip = base + 215#64
  stack : (afterFinal base call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base
  live : (afterFinal base call.cpu).ms = none
  status : (afterFinal base call.cpu).regs.get .rax = 0

private theorem Invocation.final_body_cpu {base : Val} (call : Invocation base)
    (args : FinalArguments base call.cpu) {events}
    (path : LinkedRun base call.authority call.cpu events (finalEntry base call.cpu)) (rightBound) :
    (call.final_child args path rightBound).cpu = finalEntry base call.cpu := rfl

private theorem Invocation.final_body_end {base : Val} (call : Invocation base)
    (args : FinalArguments base call.cpu) {events}
    (path : LinkedRun base call.authority call.cpu events (finalEntry base call.cpu)) (rightBound) :
    execute ScalarMul.X86_64.code (call.final_child args path rightBound).cpu = afterFinal base call.cpu := rfl

attribute [local irreducible] afterFinal beforeFinal afterSum

theorem Invocation.final_run {base : Val} (call : Invocation base) (bounds : SumBounds base call.cpu) :
    ∃ events answer, FinalRun call events answer := by
  obtain ⟨_, sum⟩ := call.sum_run bounds
  obtain ⟨front, path, args⟩ := call.final_entry_path bounds
  let pre := beforeFinal base call.cpu
  let child := finalEntry base call.cpu
  let done := afterFinal base call.cpu
  have bound := call.final_right_bound args sum.stack path
  let guest := call.final_child args path bound
  have guestCPU : guest.cpu = child := call.final_body_cpu args path bound
  have guestEnd : execute ScalarMul.X86_64.code guest.cpu = done := call.final_body_end args path bound
  obtain ⟨events, answer, native, arithmetic, status, _⟩ :=
    multiply_body (base := base) (parent := call.authority) guest rfl
  have written := product_stored guest arithmetic
  have geom : FinalGeometry base call.cpu child := call.final_geometry args
  rw [guestCPU, geom.result] at written
  have modulus : (readLimbs guest.cpu.mem (ScalarMul.X86_64.tableRegion guest.cpu).base).value = order := by
    rw [guestCPU, geom.table, call.modulus_limbs_after path, order_words]
  have standard := product_value guest arithmetic modulus
  rw [guestCPU, call.final_right_words args sum.stack] at standard
  change answer.value = referenceValue order (readLimbs child.mem (ScalarMul.X86_64.leftRegion child).base).value 1 at standard
  have resultWrite : readLimbs done.mem (outputRegion call.cpu).base = answer := by
    unfold done afterFinal
    exact written
  rw [guestEnd] at native arithmetic status
  rw [guestCPU] at native arithmetic
  have memoryLink : (ScalarMul.X86_64.reordered child).mem.readSize .q
      ((ScalarMul.X86_64.reordered child).regs.get .rsp) = pre.rip + 5#64 :=
    Site.standardProduct.resume_word base pre
  have resultPC : done.rip = base + 215#64 := by
    rw [arithmetic.returns, memoryLink, args.cursor]
    change base + 210#64 + 5#64 = base + 215#64
    bv_omega
  have back : done.regs.get .rsp = (snapshotRegion call.cpu).base := by
    rw [arithmetic.stack, show (ScalarMul.X86_64.reordered child).regs.get .rsp = pre.regs.get .rsp - 8#64
      from (Site.standardProduct.call_state base pre).1, BitVec.sub_add_cancel, args.stack]
  exact ⟨front ++ events, answer, ⟨path.append native, arithmetic, resultWrite, standard, resultPC, back, arithmetic.live, status⟩⟩

end Crypto.Ed25519.ScalarReduce.X86_64
