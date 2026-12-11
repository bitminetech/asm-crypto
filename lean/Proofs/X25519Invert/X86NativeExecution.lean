import Proofs.X25519Invert.X86NativeResult

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Mul.Standard.X86_64 (publicEvents writes nthWord)
open Crypto.Poly1305.X86_64 (callerStack callerEnter entered_caller_state caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register restored_live savedBase savedOffset)

attribute [local irreducible] execute

attribute [local irreducible] runLoop

structure Returned (base : Val) (a : Authority) (s : Cpu) : Prop where
  path : LinkedReplay base a s (boundaryEvents s) (boundary s)
  stack : (loopEnd s).regs.get .rsp = callerStack s 72#64
  dest : (loopEnd s).regs.get .rbx = s.regs.get .rsi
  live : (loopEnd s).ms = none
  link : (beforeReturn s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)

private theorem return_tail {base : Val} {a : Authority} {s ready : Cpu}
    (r : EntryRegions a s) (rights : CodeRights base a)
    (code : Crypto.Poly1305.X86_64.loaded instructions base ready)
    (pc : ready.rip = base + 0xce#64) (stack : ready.regs.get .rsp = callerStack s 72#64) (live : ready.ms = none)
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (readLink : ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    LinkedReplay base a ready (publicEvents (returnCode 72#64 4) ready)
      (execute (returnCode 72#64 4) ready) := by
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [release_coordinates s ready stack, readLink]
    exact canonicalLink
  have normal := caller_leave_execution ready 72#64 4 live target
  have finished : (execute (returnCode 72#64 4) ready).ms = none :=
    (congrArg Cpu.ms normal).trans ((restored_live ready 72#64 4).trans live)
  exact fragment_replay_observed entry_fragments.2.2.2 pc code rights.caller
    (return_grants r live stack) finished

private theorem finish_native {base : Val} {a : Authority} {s current : Cpu} {before : List Event}
    (prefixPath : LinkedReplay base a s before current)
    (r : EntryRegions a s) (rights : CodeRights base a)
    (code : Crypto.Poly1305.X86_64.loaded instructions base s)
    (pc : current.rip = base + 0xab#64) (stack : current.regs.get .rsp = callerStack s 72#64)
    (dest : current.regs.get .rbx = s.regs.get .rsi) (live : current.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (readOnly : ∀ p, (returnSlot s).Contains p → ¬a.writable p) :
    let ready := execute finishBody current
    LinkedReplay base a s
      ((before ++ publicEvents finishBody current) ++ publicEvents (returnCode 72#64 4) ready)
      (execute (returnCode 72#64 4) ready) ∧
    ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  let ready := execute finishBody current
  obtain ⟨copyPC, copyStack, copyLive⟩ := finish_control current live
  have copied := fragment_replay_observed entry_fragments.2.2.1 pc
    (prefixPath.keeps_code rights.caller code) rights.caller (finish_grants r live stack dest) copyLive
  have front := prefixPath.append copied
  have returnRead := ready_link r front readOnly
  have nextPC : ready.rip = base + 0xce#64 :=
    copyPC.trans ((congrArg (· + 35#64) pc).trans (BitVec.add_assoc base 0xab#64 35#64))
  have tail := return_tail r rights (front.keeps_code rights.caller code) nextPC (copyStack.trans stack) copyLive link returnRead
  exact ⟨front.append tail, returnRead⟩

theorem native_execution {base : Val} {a : Authority} (s : Cpu) (pc : s.rip = base) (wake : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (table : TableRights base a) (r : EntryRegions a s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (readOnly : ∀ p, (returnSlot s).Contains p → ¬a.writable p) :
    Returned base a s := by
  have entered := entry_replay s pc wake code rights r
  have codeAt := entered.path.keeps_images code rights table
  have grants := loop_grants r entered.stack entered.source
  obtain ⟨loop, finishPC, keptSP, keptDst, looping⟩ :=
    loop_replay (entryHead s) 254 (by decide) entered.start entered.counter entered.live codeAt rights table grants
  have stack : (loopEnd s).regs.get .rsp = callerStack s 72#64 := keptSP.trans entered.stack
  have dest : (loopEnd s).regs.get .rbx = s.regs.get .rsi := keptDst.trans entered.result
  have pastLoop : LinkedReplay base a s (entryEvents s ++ loopEvents 254 (by decide) (entryHead s)) (loopEnd s) :=
    entered.path.append loop
  obtain ⟨path, resultLink⟩ := finish_native pastLoop r rights code.caller finishPC stack dest looping link readOnly
  exact ⟨path, stack, dest, looping, resultLink⟩

end Crypto.X25519.Invert.X86_64
