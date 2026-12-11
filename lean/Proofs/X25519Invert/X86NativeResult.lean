import Proofs.X25519Invert.X86ABIMemory
import Proofs.X25519Invert.X86Platform

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Mul.Standard.X86_64 (publicEvents writes nthWord)
open Crypto.Poly1305.X86_64 (callerStack callerEnter entered_caller_state caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_register restored_status restored_live savedBase savedOffset)

def loopEnd (s : Cpu) := runLoop 254 (by decide) (entryHead s)
def beforeReturn (s : Cpu) := execute finishBody (loopEnd s)
def boundary (s : Cpu) := execute (returnCode 72#64 4) (beforeReturn s)

def entryEvents (s : Cpu) : List Event :=
  publicEvents (callerEnter 72#64 4) s ++ publicEvents entryBody (entryState s)

def boundaryEvents (s : Cpu) : List Event :=
  ((entryEvents s ++ loopEvents 254 (by decide) (entryHead s)) ++ publicEvents finishBody (loopEnd s)) ++
    publicEvents (returnCode 72#64 4) (beforeReturn s)

structure Entered (base : Val) (a : Authority) (s : Cpu) : Prop where
  path : LinkedReplay base a s (entryEvents s) (entryHead s)
  start : (entryHead s).rip = base + 0x3e#64
  counter : (entryHead s).regs.get .r12 = 254#64
  stack : (entryHead s).regs.get .rsp = callerStack s 72#64
  result : (entryHead s).regs.get .rbx = s.regs.get .rsi
  source : (entryHead s).regs.get .r13 = s.regs.get .rdi
  live : (entryHead s).ms = none

theorem entry_replay {base : Val} {a : Authority} (s : Cpu) (pc : s.rip = base) (wake : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (r : EntryRegions a s) : Entered base a s := by
  have stackEffect : execute (callerEnter 72#64 4) s = entryState s := caller_enter_execution _ _ _ wake
  obtain ⟨live, entryPC, regs, _⟩ := entered_caller_state s 72#64 4
  have status : (entryState s).ms = none := live.trans wake
  have first := fragment_replay_observed entry_fragments.1
    (show s.rip = base + BitVec.ofNat 64 0 by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc)
    code.caller rights.caller (enter_grants r wake) (stackEffect.symm ▸ status)
  rw [stackEffect] at first
  have firstPC : (entryState s).rip = base + BitVec.ofNat 64 14 := by
    rw [show (entryState s).rip = _ from entryPC, pc]
    rfl
  obtain ⟨_, stack, output, input, count, next, still⟩ := initialize_effect (entryState s) status
  have second := fragment_replay_observed entry_fragments.2.1 firstPC
    (first.keeps_code rights.caller code.caller) rights.caller (init_grants r wake) still
  refine ⟨first.append second, ?_, count, ?_, ?_, ?_, still⟩
  · change (execute entryBody (entryState s)).rip = _
    rw [next, firstPC, BitVec.add_assoc]
    rfl
  · change (execute entryBody (entryState s)).regs.get .rsp = _
    rw [stack, show (entryState s).regs = _ from regs, Regs.get_set_same]
  · change (execute entryBody (entryState s)).regs.get .rbx = _
    rw [output, show (entryState s).regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
  · change (execute entryBody (entryState s)).regs.get .r13 = _
    rw [input, show (entryState s).regs = _ from regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)]

structure NativeResult (s out : Cpu) : Prop where
  value : EthLib.Base.ByteOrder.ofLE (outputWords s out).bytes = representative (inputWords s).bytes
  success : out.regs.get .rax = 0
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  live : out.ms = none

theorem ready_link {a : Authority} {s ready : Cpu} {base : Val} {events : List Event}
    (r : EntryRegions a s) (path : LinkedReplay base a s events ready)
    (readOnly : ∀ p, (returnSlot s).Contains p → ¬a.writable p) :
    ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr
  intro j hj
  exact path.keeps_unwritable _ (readOnly _ (caller_region_contains_offset _ r.linkValid j hj))

theorem release_coordinates (s ready : Cpu) (stack : ready.regs.get .rsp = callerStack s 72#64) :
    ready.regs.get .rsp + 72#64 + 48#64 = s.regs.get .rsp := by
  rw [stack]
  change s.regs.get .rsp - 48#64 - 72#64 + 72#64 + 48#64 = _
  rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]

private theorem output_value {a : Authority} {s current : Cpu} (r : EntryRegions a s)
    (stack : current.regs.get .rsp = callerStack s 72#64) (dst : current.regs.get .rbx = s.regs.get .rsi)
    (live : current.ms = none) (out : Cpu) (memory : out.mem = (execute finishBody current).mem) :
    outputWords s out = accumulator current := by
  obtain ⟨stored, _, _, _, _⟩ := finish_effect current live (finish_separation r stack dst)
  unfold outputWords
  rw [words_as_read, memory, stored, dst]
  exact read_written _ _ _

attribute [local irreducible] execute

set_option maxHeartbeats 70000 in
theorem result_after_return {a : Authority} {s current : Cpu} (r : EntryRegions a s)
    (wake : s.ms = none) (stack : current.regs.get .rsp = callerStack s 72#64)
    (dest : current.regs.get .rbx = s.regs.get .rsi) (live : current.ms = none)
    (loopFrame : ∀ p, OutsideLoop (callerStack s 72#64) p →
      (Crypto.X86_64.byteView current.mem).cells p = (Crypto.X86_64.byteView (entryHead s).mem).cells p)
    (value : EthLib.Base.ByteOrder.ofLE (accumulator current).bytes = representative (inputWords s).bytes)
    (status : current.regs.get .rax = 0)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (returnRead : (execute finishBody current).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (platform : platformState (execute (returnCode 72#64 4) (execute finishBody current)) = platformState s) :
    NativeResult s (execute (returnCode 72#64 4) (execute finishBody current)) := by
  let ready := execute finishBody current
  let out := execute (returnCode 72#64 4) ready
  obtain ⟨_, copyStack, copyLive⟩ := finish_control current live
  have returnSP : ready.regs.get .rsp = callerStack s 72#64 := copyStack.trans stack
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [release_coordinates s ready returnSP, show ready.mem.readSize .q (s.regs.get .rsp) = _ from returnRead]
    exact link
  have endEffect : out = restoredState ready 72#64 4 := caller_leave_execution _ _ _ copyLive target
  obtain ⟨spFinal, pcFinal, memFinal⟩ := restored_stack_and_link ready 72#64 4
  have finalMem : out.mem = ready.mem := (congrArg Cpu.mem endEffect).trans memFinal
  have outWords : outputWords s out = accumulator current := output_value r stack dest live out finalMem
  change NativeResult s out
  refine ⟨outWords.symm ▸ value, ?_, ?_, ?_, ?_, platform, ?_⟩
  · have kept := (finish_effect current live (finish_separation r stack dest)).2.2.2.2
    exact (congrArg (fun s : Cpu => s.regs.get .rax) endEffect).trans
      ((restored_status ready 72#64 4).trans (kept.trans status))
  · calc
      out.rip = (restoredState ready 72#64 4).rip := congrArg Cpu.rip endEffect
      _ = ready.mem.readSize .q (ready.regs.get .rsp + 72#64 + 48#64) := pcFinal
      _ = ready.mem.readSize .q (s.regs.get .rsp) := congrArg (ready.mem.readSize .q) (release_coordinates s ready returnSP)
      _ = _ := returnRead
  · calc
      out.regs.get .rsp = (restoredState ready 72#64 4).regs.get .rsp := congrArg (fun c : Cpu => c.regs.get .rsp) endEffect
      _ = (ready.regs.get .rsp + 72#64) + 56#64 := spFinal
      _ = (ready.regs.get .rsp + 72#64 + 48#64) + 8#64 :=
        (BitVec.add_assoc (ready.regs.get .rsp + 72#64) 48#64 8#64).symm
      _ = _ := congrArg (· + 8#64) (release_coordinates s ready returnSP)
  · intro i
    have addr : ready.regs.get .rsp + 72#64 = savedBase s := by
      rw [returnSP, savedBase, callerStack, BitVec.sub_add_cancel]
    calc
      out.regs.get (savedReg i) = (restoredState ready 72#64 4).regs.get (savedReg i) :=
        congrArg (fun c : Cpu => c.regs.get (savedReg i)) endEffect
      _ = ready.mem.readSize .q (ready.regs.get .rsp + 72#64 + BitVec.ofNat 64 (8 * (5 - i.val))) :=
        restored_register _ _ _ i
      _ = ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) :=
        congrArg (fun sp => ready.mem.readSize .q (sp + BitVec.ofNat 64 (savedOffset i))) addr
      _ = _ := ready_saved r wake stack dest live loopFrame i
  · exact (congrArg Cpu.ms endEffect).trans ((restored_live _ _ _).trans copyLive)


end Crypto.X25519.Invert.X86_64
