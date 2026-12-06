import Proofs.Ed25519ScalarReduce.X86SumRun
import Proofs.Ed25519ScalarReduce.X86FinalArgs

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

def beforeFinal (base : Val) (s : Cpu) := execute finalArgs (afterSum base s)
abbrev finalEntry (base : Val) (s : Cpu) := Site.standardProduct.called base (beforeFinal base s)

structure FinalArguments (base : Val) (s : Cpu) : Prop where
  cursor : (beforeFinal base s).rip = base + 210#64
  stack : (beforeFinal base s).regs.get .rsp = (snapshotRegion s).base
  left : (beforeFinal base s).regs.get .rdi = (snapshotRegion s).base
  right : (beforeFinal base s).regs.get .rsi = (snapshotRegion s).base + 32#64
  table : (beforeFinal base s).regs.get .rdx = (poolRegion base).base
  result : (beforeFinal base s).regs.get .rcx = s.regs.get .rsi
  memory : (beforeFinal base s).mem = oneMemory (afterSum base s)
  live : (beforeFinal base s).ms = none

private theorem final_view (s : Cpu) (live : s.ms = none) :
    (execute finalArgs s).regs.get .rsp = s.regs.get .rsp ∧
    (execute finalArgs s).regs.get .rdi = s.regs.get .rsp ∧
    (execute finalArgs s).regs.get .rsi = s.regs.get .rsp + 32#64 ∧
    (execute finalArgs s).regs.get .rdx = s.regs.get .rbp ∧
    (execute finalArgs s).regs.get .rcx = s.regs.get .rbx ∧
    (execute finalArgs s).mem = oneMemory s ∧ (execute finalArgs s).ms = none := by
  rw [final_args_split, execute_append, write_one_effect s live]
  have view := final_pointer_effect {s with mem := oneMemory s, rip := s.rip + 36#64} live
  exact ⟨view.stack, view.first, view.second, view.third, view.fourth, view.memory, view.live⟩

attribute [local irreducible] afterSum afterUpper beforeSum

theorem SumRun.final_arguments {base : Val} {call : Invocation base} {events}
    (sum : SumRun call events) : FinalArguments base call.cpu := by
  let s := afterSum base call.cpu
  let out := beforeFinal base call.cpu
  have view := final_view s sum.live
  have pc : out.rip = base + 210#64 := by
    have advance : out.rip = s.rip + 50#64 := (middle_rip s).2.2 view.2.2.2.2.2.2
    rw [advance, sum.pc]
    bv_omega
  exact ⟨pc, view.1.trans sum.stack, view.2.1.trans sum.stack,
    view.2.2.1.trans (congrArg (· + 32#64) sum.stack), view.2.2.2.1.trans sum.pool,
    view.2.2.2.2.1.trans sum.resultPointer, view.2.2.2.2.2.1, view.2.2.2.2.2.2⟩

theorem Invocation.literal_write {base : Val} (call : Invocation base) {events} (sum : SumRun call events)
    (off : Nat) (inside : off + 8 ≤ 128) :
    DataPermitted call.authority ⟨true, (afterSum base call.cpu).regs.get .rsp + BitVec.ofNat 64 off, 8⟩ := by
  rintro p ⟨j, bound, rfl⟩
  have loc : (snapshotRegion call.cpu).base = (scratchRegion call.cpu).base + BitVec.ofNat 64 56 := by
    change call.cpu.regs.get .rsp - 184#64 = call.cpu.regs.get .rsp - 240#64 + 56#64
    bv_omega
  change canonical ((afterSum base call.cpu).regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
    call.authority.writable ((afterSum base call.cpu).regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [sum.stack, loc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact call.scratchWrite _ (caller_region_contains_offset _ call.scratch.extent _ (by
    change 56 + (off + j) < 240
    change j < 8 at bound
    omega))

theorem Invocation.final_entry_path {base : Val} (call : Invocation base) (bounds : SumBounds base call.cpu) :
    ∃ events, LinkedRun base call.authority call.cpu events (finalEntry base call.cpu) ∧ FinalArguments base call.cpu := by
  obtain ⟨_, sum⟩ := call.sum_run bounds
  let s := afterSum base call.cpu
  let pre := beforeFinal base call.cpu
  have args := sum.final_arguments
  have here : s.rip = base + BitVec.ofNat 64 160 := sum.pc
  have text := sum.path.keeps_code (call.code_rights .entry) (call.code .entry)
  have grants := final_arguments_granted call.authority s sum.live (call.literal_write sum 32 (by decide))
    (call.literal_write sum 40 (by decide)) (call.literal_write sum 48 (by decide)) (call.literal_write sum 56 (by decide))
  obtain ⟨_, middle, _⟩ := call.entry_fragment entry_sites.2.2.2.1 here text grants args.live
  have image := middle.keeps_code (call.code_rights .entry) text
  have dispatch := call.call_path .standardProduct pre args.cursor args.stack args.live image
  exact ⟨_, (sum.path.append middle).append dispatch, args⟩

end Crypto.Ed25519.ScalarReduce.X86_64
