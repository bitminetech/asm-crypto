import Proofs.AES128GCMAD.X86EntryGrants

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state execute_append)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations encrypt4_pushes_outside)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperEnter wrapperStack wrapperInputCount)

def readSealed (s : Cpu) : Cpu := execute inputHeader (wrapperEnter s)

structure WrapperArguments (origin out : Cpu) : Prop where
  key : out.regs.get .rbx = origin.regs.get .rdi
  nonce : out.regs.get .rbp = origin.regs.get .rsi
  sealed : out.regs.get .r12 = origin.regs.get .rdx
  associated : out.regs.get .r13 = origin.regs.get .rcx
  output : out.regs.get .r14 = origin.regs.get .r8

theorem WrapperArguments.kept {origin s out : Cpu} (args : WrapperArguments origin s)
    (keep : ∀ r ∈ ([GPR.rbx, .rbp, .r12, .r13, .r14] : List GPR), out.regs.get r = s.regs.get r) :
    WrapperArguments origin out :=
  ⟨(keep .rbx (by simp)).trans args.key, (keep .rbp (by simp)).trans args.nonce,
    (keep .r12 (by simp)).trans args.sealed, (keep .r13 (by simp)).trans args.associated,
    (keep .r14 (by simp)).trans args.output⟩

structure HeaderRead {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  pc : out.rip = wrapperPC base 0x2a
  live : out.ms = none
  stack : out.regs.get .rsp = wrapperStack call.cpu
  memory : out.mem = pushedMemory call.cpu 6
  status : out.regs.get .rax = 3#64
  count : out.regs.get .r15 = wrapperInputCount call.cpu
  arguments : WrapperArguments call.cpu out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3900000 in
theorem read_sealed {base : Val} (call : Invocation base) :
    LinkedReplay (family base) call.authority call.cpu (observations (callerEnter 824#64 7 ++ inputHeader) call.cpu)
      (readSealed call.cpu) ∧ HeaderRead call (readSealed call.cpu) := by
  let entered := wrapperEnter call.cpu
  let out := readSealed call.cpu
  have shape : entered = _ := caller_enter_execution call.cpu 824#64 7 call.live
  obtain ⟨status, pc, regs, mem⟩ := entered_caller_state call.cpu 824#64 7
  have active : entered.ms = none := (congrArg Cpu.ms shape).trans (status.trans call.live)
  have memory : entered.mem = pushedMemory call.cpu 6 := (congrArg Cpu.mem shape).trans mem
  have entryPC : entered.rip = call.cpu.rip + 17#64 := (congrArg Cpu.rip shape).trans pc
  have entryRegs : entered.regs = call.cpu.regs.set .rsp (wrapperStack call.cpu) := (congrArg Cpu.regs shape).trans regs
  have count : wrapperInputCount entered = wrapperInputCount call.cpu := by
    rw [wrapperInputCount, wrapperInputCount, entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx), memory]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    exact encrypt4_pushes_outside call.cpu _ ((wrapper_header_read call).count ⟨j, hj⟩)
  obtain ⟨result, length, _, stack, outMem, next, running⟩ := input_header_effect entered active
  have outPC : out.rip = wrapperPC base 0x2a := by
    change (execute inputHeader entered).rip = _
    rw [next, entryPC, call.pc, wrapper_pc_plus, wrapper_pc_plus]
  have outStack : out.regs.get .rsp = wrapperStack call.cpu := by
    change (execute inputHeader entered).regs.get .rsp = _
    rw [stack, entryRegs, Regs.get_set_same]
  have registers := input_header_registers entered active
  have args : WrapperArguments call.cpu out := by
    constructor <;> change (execute inputHeader entered).regs.get _ = _ <;>
      rw [registers, entryRegs] <;> simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same]
  have path := wrapper_fragment checked_fragments.1 call.pc (call.images .wrapper) (call.imagesAllowed .wrapper)
    (entry_grants call) (by rw [execute_append]; exact running)
  rw [execute_append] at path
  exact ⟨path, ⟨outPC, running, outStack, outMem.trans memory, result, length.trans count, args⟩⟩

end Crypto.AES128GCMAD.X86_64
