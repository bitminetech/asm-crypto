import Proofs.BlsFp2Mul.X86Invocation

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.AES128CTR.X86_64 (observations)

def operationImage : Operation → Image
  | .multiply => .montgomery
  | .add => .addition
  | .subtract => .subtract

theorem callee_image (site : CallSite) (s : Cpu) :
    x86Callee site s.rip = (operationImage site.operation).address s := by
  cases site <;> rfl

def actualArgs (site : CallSite) (s : Cpu) := execute (operationArgs site) s

def actualEntry (site : CallSite) (start s : Cpu) := x86Entered site start.rip (actualArgs site s)

structure CallReady (site : CallSite) (start curr : Cpu) : Prop where
  callee : (actualEntry site start curr).rip = (operationImage site.operation).address start
  link : (actualEntry site start curr).mem.readSize .q ((actualEntry site start curr).regs.get .rsp) =
    x86Resume site start.rip
  stack : (actualEntry site start curr).regs.get .rsp = curr.regs.get .rsp - 8#64
  destination : (actualEntry site start curr).regs.get .rdi = resolved curr site.arguments.destination
  left : (actualEntry site start curr).regs.get .rsi = resolved curr site.arguments.left
  right : (actualEntry site start curr).regs.get .rdx = resolved curr site.arguments.right
  outSaved : (actualEntry site start curr).regs.get .rbx = curr.regs.get .rbx
  leftSaved : (actualEntry site start curr).regs.get .rbp = curr.regs.get .rbp
  rightSaved : (actualEntry site start curr).regs.get .r12 = curr.regs.get .r12
  memory : (actualEntry site start curr).mem = curr.mem.writeSize .q (curr.regs.get .rsp - 8#64)
    (x86Resume site start.rip)
  live : (actualEntry site start curr).ms = none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem args_pc (site : CallSite) (start curr : Cpu) (live : curr.ms = none)
    (sitePC : curr.rip = start.rip + BitVec.ofNat 64 (CallSite.prepareOffset site)) :
    (actualArgs site curr).rip = start.rip + BitVec.ofNat 64 site.x86Offset := by
  cases site <;>
    simp (config := {decide := true}) [actualArgs, operationArgs, firstMulArgs, secondMulArgs, leftAddArgs,
      rightAddArgs, crossMulArgs, crossSub0Args, crossSub1Args, realSubArgs, address, execute, lea_reg,
      live, sitePC, CallSite.prepareOffset, CallSite.x86Offset, BitVec.add_assoc]

theorem args_grants (a : Authority) (site : CallSite) (s : Cpu) : DataGrants a (operationArgs site) s := by
  cases site <;> exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem prepare_call (site : CallSite) (start curr : Cpu) (live : curr.ms = none) :
    CallReady site start curr := by
  let args := actualArgs site curr
  have prep : Prepared site curr args := arguments_ready site curr live
  have reg (r : GPR) (other : r ≠ .rsp) : (actualEntry site start curr).regs.get r = args.regs.get r := by
    simp [actualEntry, x86Entered, Regs.get_set_ne, Ne.symm other] <;> rfl
  have stack : (actualEntry site start curr).regs.get .rsp = args.regs.get .rsp - 8#64 := by
    simp [actualEntry, x86Entered, Regs.get_set_same] <;> rfl
  refine ⟨callee_image site start, ?_, stack.trans (congrArg (· - 8#64) prep.stack),
    (reg _ (by decide)).trans prep.destination, (reg _ (by decide)).trans prep.left,
    (reg _ (by decide)).trans prep.right, (reg _ (by decide)).trans prep.resultPointer,
    (reg _ (by decide)).trans prep.leftPointer, (reg _ (by decide)).trans prep.rightPointer, ?_, prep.live⟩
  · simp only [actualEntry, x86Entered, Regs.get_set_same]
    exact readSize_writeSize_q _ _ _
  · change args.mem.writeSize .q (args.regs.get .rsp - 8#64) _ = _
    rw [prep.memory, prep.stack]

theorem enter_prepared {start curr : Cpu} {a : Authority} (site : CallSite) (places : Placed start curr a)
    (sitePC : curr.rip = start.rip + BitVec.ofNat 64 (CallSite.prepareOffset site))
    (live : curr.ms = none) (target : canonical (x86Callee site start.rip) = true)
    (stack : ∀ i, i < 8 → canonical (curr.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
      a.writable (curr.regs.get .rsp - 8#64 + BitVec.ofNat 64 i)) :
    Path start a curr (observations (operationArgs site) curr ++ [callEvent site (actualArgs site curr)])
      (actualEntry site start curr) ∧ CallReady site start curr := by
  let args := actualArgs site curr
  have prep : Prepared site curr args := arguments_ready site curr live
  obtain ⟨events, replay, step⟩ := wrapper_fragment places (argument_fragments site).1 sitePC
    (args_grants a site curr) (argument_fragments site).2 (show execute (operationArgs site) curr = args from rfl)
    prep.live
  have write (i : Nat) (fits : i < 8) :
      canonical (args.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
        a.writable (args.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) := by
    rw [prep.stack]
    exact stack i fits
  have call := enter_site site (step.keeps_placed places) (args_pc site start curr live sitePC) prep.live target write
  rw [wrapper_observation replay (argument_fragments site).2] at step
  exact ⟨step.append call, prepare_call site start curr live⟩

end Crypto.BlsFp2Mul.X86_64
