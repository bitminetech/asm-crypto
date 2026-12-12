import Proofs.KzgDomain.Qualified.X86Correctness
import Proofs.KzgDomain.Qualified.X86RootPublic
import Proofs.KzgDomain.Qualified.X86ReversePublic

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.KzgBitReversal.X86_64 (domain_call_trace callCode)
open Crypto.Keccak256 (byteLength)

private theorem reverse_observation {profile : Profile} {base : Val} {a b left right : Cpu}
    {c : Invocation profile base a} {d : Invocation profile base b} (west : ReversalReady profile base a left) (east : ReversalReady profile base b right)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (dest : a.regs.get .rdi = b.regs.get .rdi) :
    Crypto.KzgBitReversal.X86_64.observations (callCode 12 32) left =
      Crypto.KzgBitReversal.X86_64.observations (callCode 12 32) right := by
  have sameSP := west.stack.trans ((congrArg (· - 64#64) stack).trans east.stack.symm)
  exact domain_call_trace (c.native_reversal west) (d.native_reversal east) rfl rfl
    (west.dest.trans (dest.trans east.dest.symm)) sameSP (west.length.trans east.length.symm)
    (west.stride.trans east.stride.symm)

private theorem finish_observation {s t : Cpu} (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    observations finishCode s = observations finishCode t :=
  Crypto.Kzg.FrPow.X86_64.return_public 8#64 live live' pc stack

private theorem end_stack {profile : Profile} {base : Val} {s entry out : Cpu} {c : Invocation profile base s} {ready : ReversalReady profile base s entry}
    {env : Environment c} {tick : Nat} {events : List Event} (run : ReversalRun c ready env tick events out) :
    out.regs.get .rsp = s.regs.get .rsp - 56#64 := by
  rw [run.result.abi.stack]
  change entry.regs.get .rsp + 8#64 = _
  rw [ready.stack, childStack, show (64#64 : Val) = 56#64 + 8#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxHeartbeats 4000000 in
theorem paired_scheduled {profile : Profile} {base : Val} {a b : Call profile base} (leftEnv : Environment a.ready) (rightEnv : Environment b.ready)
    (shared : PublicCall a b) :
    ∃ trace left right, Scheduled a leftEnv trace left ∧ Scheduled b rightEnv trace right := by
  obtain ⟨firstA, memoryA, enterA⟩ := a.ready.first_call leftEnv
  obtain ⟨firstB, memoryB, enterB⟩ := b.ready.first_call rightEnv
  have sameBefore : firstA = firstB := enterA.tracePublic.trans ((congrArg (enterTrace base) shared.stack).trans enterB.tracePublic.symm)
  subst firstB
  have sameStack := a.ready.root_entry_stack.trans ((congrArg (· - 64#64) shared.stack).trans b.ready.root_entry_stack.symm)
  have sameInput := a.ready.root_entry_rdi.trans b.ready.root_entry_rdi.symm
  have sameDest := a.ready.root_entry_rsi.trans (shared.destination.trans b.ready.root_entry_rsi.symm)
  obtain ⟨serialA, serialB, rootTrace, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.domain_paired_replay a.ready.native_roots.borrowed b.ready.native_roots.borrowed sameStack sameInput sameDest
  obtain ⟨midA, rootA⟩ := a.ready.schedule_roots leftEnv firstA.length memoryA enterA.cells resultA pathA
  obtain ⟨midB, rootB⟩ := b.ready.schedule_roots rightEnv firstA.length memoryB enterB.cells resultB pathB
  obtain ⟨callA, entryA, secondA⟩ := enterA.run_second rootA
  obtain ⟨callB, entryB, secondB⟩ := enterB.run_second rootB
  have midStack := rootA.middle_arguments.2.1.trans ((congrArg (· - 56#64) shared.stack).trans rootB.middle_arguments.2.1.symm)
  have sameCall := secondA.observe.trans ((congrArg (reversalTrace profile base) midStack).trans secondB.observe.symm)
  subst callB
  obtain ⟨bitA, reversedA, revA⟩ :=
    a.ready.run_reversal secondA.ready leftEnv (firstA.length + rootTrace.length + callA.length)
  obtain ⟨bitB, reversedB, revB⟩ :=
    b.ready.run_reversal secondB.ready rightEnv (firstA.length + rootTrace.length + callA.length)
  obtain ⟨_, traceA⟩ := revA.traceNative
  obtain ⟨_, traceB⟩ := revB.traceNative
  have sameBit := traceA.observations_eq.trans
    ((reverse_observation (c := a.ready) (d := b.ready) secondA.ready secondB.ready shared.stack shared.destination).trans
      traceB.observations_eq.symm)
  subst bitB
  obtain ⟨exitA, outA, finishA⟩ := enterA.run_finish rootA secondA revA
  obtain ⟨exitB, outB, finishB⟩ := enterB.run_finish rootB secondB revB
  have pcA := revA.result.abi.link.trans secondA.ready.link
  have pcB := revB.result.abi.link.trans secondB.ready.link
  have sameSP := (end_stack revA).trans ((congrArg (· - 56#64) shared.stack).trans (end_stack revB).symm)
  have sameExit : exitA = exitB := finishA.nativeTrace.trans
    ((finish_observation revA.result.abi.live revB.result.abi.live (pcA.trans pcB.symm) sameSP).trans
      finishB.nativeTrace.symm)
  subst exitB
  exact ⟨_, outA, outB, .phases enterA rootA secondA revA finishA, .phases enterB rootB secondB revB finishB⟩

end Crypto.Kzg.Domain.Qualified.X86_64
