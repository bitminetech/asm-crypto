import Proofs.Ed25519ScalarReduce.X86LowerInputs

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (NativeResult)
open Crypto.X86_64 (Event savedReg)

def afterLower (base : Val) (s : Cpu) : Cpu :=
  execute ScalarMul.X86_64.code (lowerEntry base s)

structure LowerRun {base : Val} (call : Invocation base) (events : List Event) (answer : Words) : Prop where
  path : LinkedRun base call.authority (beforeFirst call.cpu) events (afterLower base call.cpu)
  value : NativeResult (ScalarMul.X86_64.reordered (lowerEntry base call.cpu)) (afterLower base call.cpu) answer
  pc : (afterLower base call.cpu).rip = base + 117#64
  stack : (afterLower base call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base
  live : (afterLower base call.cpu).ms = none
  status : (afterLower base call.cpu).regs.get .rax = 0
  output : (afterLower base call.cpu).regs.get .rbx = call.cpu.regs.get .rsi
  pool : (afterLower base call.cpu).regs.get .rbp = (poolRegion base).base
  steps : events.length = 1 + ScalarMul.X86_64.code.length

private theorem lower_body_state {base : Val} (call : Invocation base) :
    execute ScalarMul.X86_64.code call.lower_input.cpu = afterLower base call.cpu := rfl

theorem lower_input_state {base : Val} (call : Invocation base) :
    call.lower_input.cpu = lowerEntry base call.cpu := rfl

attribute [local irreducible] afterLower beforeFirst

theorem Invocation.lower_run {base : Val} (call : Invocation base) :
    ∃ events answer, LowerRun call events answer := by
  let pre := beforeFirst call.cpu
  let child := lowerEntry base call.cpu
  let done := afterLower base call.cpu
  have view := call.first_arguments
  have fetched : Crypto.X86_64.FieldReplay.loaded image base pre := by
    intro i inside
    have inText := caller_region_contains_offset (Text.entry.region base) (call.codeValid .entry) i inside
    have same := call.before_first_outside _ (fun hit => call.scratchCode .entry _ ⟨hit, inText⟩)
    exact (congrArg UInt8.ofBitVec same).trans (call.code .entry i inside)
  have cursor : pre.rip = base + BitVec.ofNat 64 Site.lowerProduct.offset := view.1
  have stack : pre.regs.get .rsp = call.cpu.regs.get .rsp - 184#64 := view.2.1
  have live : pre.ms = none := view.2.2.2.2.2.2.2.2.2
  have beginPath := call.call_path .lowerProduct pre cursor stack live fetched
  obtain ⟨events, answer, run, arithmetic, status, steps⟩ :=
    multiply_body (base := base) (parent := call.authority) call.lower_input rfl
  rw [lower_body_state call] at run arithmetic status
  rw [lower_input_state call] at run arithmetic
  have arithmetic : NativeResult (ScalarMul.X86_64.reordered child) done answer := arithmetic
  have memoryLink : (ScalarMul.X86_64.reordered child).mem.readSize .q
      ((ScalarMul.X86_64.reordered child).regs.get .rsp) = pre.rip + 5#64 :=
    Site.lowerProduct.resume_word base pre
  have pc : done.rip = base + 117#64 := by
    rw [arithmetic.returns, memoryLink, cursor]
    change base + 112#64 + 5#64 = base + 117#64
    bv_omega
  have back : done.regs.get .rsp = (snapshotRegion call.cpu).base := by
    rw [arithmetic.stack, show (ScalarMul.X86_64.reordered child).regs.get .rsp = pre.regs.get .rsp - 8#64
      from (Site.lowerProduct.call_state base pre).1, BitVec.sub_add_cancel]
    exact view.2.1
  have out : done.regs.get .rbx = call.cpu.regs.get .rsi :=
    (arithmetic.saved 0).trans (((Site.lowerProduct.call_state base pre).2.1 .rbx (by decide)).trans
      view.2.2.2.2.2.2.1)
  have constants : done.regs.get .rbp = (poolRegion base).base :=
    (arithmetic.saved 1).trans (((Site.lowerProduct.call_state base pre).2.1 .rbp (by decide)).trans
      view.2.2.2.2.2.2.2.1)
  refine ⟨Site.lowerProduct.event pre :: events, answer, ⟨?_, arithmetic, pc, back, arithmetic.live, status, out, constants, ?_⟩⟩
  · exact beginPath.append run
  · simp [steps, Nat.add_comm]

end Crypto.Ed25519.ScalarReduce.X86_64
