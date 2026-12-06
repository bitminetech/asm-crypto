import Proofs.Ed25519ScalarReduce.X86UpperInputs

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (NativeResult)
open Crypto.X86_64 (Event)

def afterUpper (base : Val) (s : Cpu) : Cpu :=
  execute ScalarMul.X86_64.code (upperEntry base s)

structure UpperRun {base : Val} (call : Invocation base) (events : List Event) (answer : Words) : Prop where
  path : LinkedRun base call.authority call.cpu events (afterUpper base call.cpu)
  value : NativeResult (ScalarMul.X86_64.reordered (upperEntry base call.cpu)) (afterUpper base call.cpu) answer
  pc : (afterUpper base call.cpu).rip = base + 139#64
  stack : (afterUpper base call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base
  live : (afterUpper base call.cpu).ms = none
  status : (afterUpper base call.cpu).regs.get .rax = 0
  output : (afterUpper base call.cpu).regs.get .rbx = call.cpu.regs.get .rsi
  pool : (afterUpper base call.cpu).regs.get .rbp = (poolRegion base).base

private theorem upper_body_state {base : Val} (call : Invocation base) (args : UpperArguments base call.cpu) {events}
    (path : LinkedRun base call.authority call.cpu events (upperEntry base call.cpu)) :
    execute ScalarMul.X86_64.code (call.upper_child args path).cpu = afterUpper base call.cpu := rfl

theorem upper_input_state {base : Val} (call : Invocation base) (args : UpperArguments base call.cpu) {events}
    (path : LinkedRun base call.authority call.cpu events (upperEntry base call.cpu)) :
    (call.upper_child args path).cpu = upperEntry base call.cpu := rfl

attribute [local irreducible] afterLower afterUpper beforeFirst beforeUpper

theorem Invocation.upper_run {base : Val} (call : Invocation base) :
    ∃ events answer, UpperRun call events answer := by
  obtain ⟨_, prelude, args⟩ := call.upper_entry_path
  let pre := beforeUpper base call.cpu
  let child := upperEntry base call.cpu
  let done := afterUpper base call.cpu
  obtain ⟨events, answer, run, arithmetic, status, _⟩ :=
    multiply_body (base := base) (parent := call.authority) (call.upper_child args prelude) rfl
  rw [upper_body_state call args prelude] at run arithmetic status
  rw [upper_input_state call args prelude] at run arithmetic
  have value : NativeResult (ScalarMul.X86_64.reordered child) done answer := arithmetic
  have word : (ScalarMul.X86_64.reordered child).mem.readSize .q
      ((ScalarMul.X86_64.reordered child).regs.get .rsp) = pre.rip + 5#64 := Site.upperProduct.resume_word base pre
  have pc : done.rip = base + 139#64 := by
    rw [value.returns, word, args.cursor]
    bv_omega
  have stack : done.regs.get .rsp = (snapshotRegion call.cpu).base := by
    rw [value.stack, show (ScalarMul.X86_64.reordered child).regs.get .rsp = pre.regs.get .rsp - 8#64
      from (Site.upperProduct.call_state base pre).1, BitVec.sub_add_cancel]
    exact args.stack
  have out : done.regs.get .rbx = call.cpu.regs.get .rsi :=
    (value.saved 0).trans (((Site.upperProduct.call_state base pre).2.1 .rbx (by decide)).trans args.resultPointer)
  have pool : done.regs.get .rbp = (poolRegion base).base :=
    (value.saved 1).trans (((Site.upperProduct.call_state base pre).2.1 .rbp (by decide)).trans args.pool)
  exact ⟨_, answer, ⟨prelude.append run, value, pc, stack, value.live, status, out, pool⟩⟩

end Crypto.Ed25519.ScalarReduce.X86_64
