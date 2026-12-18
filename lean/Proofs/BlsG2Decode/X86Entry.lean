import Proofs.BlsG2Decode.X86Fragments
import Proofs.BlsG1Uncompress.X86CaptureReplay
import Proofs.HMACSHA256.X86Setup

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants grants_from_events)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call pushedMemory saveSlots saveEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state execute_append move move_effect
  leaWord lea_word_effect)

def capture : List Instr :=
  callerEnter 312#64 7 ++ [move .rbx .rdi, move .rbp .rsi, leaWord .rsi .rsp 0 4]

def subgroupArgs : List Instr := [leaWord .rdi .rsp 0 4, leaWord .rsi .rsp 288 8]

inductive CallSite where
  | parser | subgroup

def CallSite.offset : CallSite → Nat
  | .parser => 27
  | .subgroup => 53

def CallSite.displacement : CallSite → Val
  | .parser => BitVec.ofInt 64 (-1536)
  | .subgroup => BitVec.ofInt 64 (-2842)

def CallSite.destination (site : CallSite) (base : Val) : Val :=
  match site with
  | .parser => parserBase base
  | .subgroup => subgroupBase base

def CallSite.link (site : CallSite) (base : Val) : Val :=
  base + BitVec.ofNat 64 (site.offset + 5)

def CallSite.instruction (site : CallSite) : Instr := ⟨.call (.rel site.displacement), 5⟩

theorem entry_checks (adx : Bool) :
    checkFragmentIn (bytes adx) 0 capture = true ∧ checkFragmentIn (bytes adx) 41 subgroupArgs = true := by
  cases adx <;> decide +kernel

theorem call_checks (adx : Bool) (site : CallSite) :
    decodeAt decodeChunk (bytes adx) site.offset = some site.instruction := by
  cases adx <;> cases site <;> decide +kernel

structure Captured (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp - 360#64
  input : t.regs.get .rdi = s.regs.get .rdi
  inputSaved : t.regs.get .rbx = s.regs.get .rdi
  outputSaved : t.regs.get .rbp = s.regs.get .rsi
  scratch : t.regs.get .rsi = t.regs.get .rsp
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 27#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 312#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, lea_word_effect, alive, live, atMoves,
      registers, memory, Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack,
      BitVec.sub_sub, BitVec.add_assoc]

structure SubgroupArgs (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  point : t.regs.get .rdi = s.regs.get .rsp
  flag : t.regs.get .rsi = s.regs.get .rsp + 288#64
  outputSaved : t.regs.get .rbp = s.regs.get .rbp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 12#64

theorem subgroup_args_effect (s : Cpu) (live : s.ms = none) : SubgroupArgs s (execute subgroupArgs s) := by
  constructor <;>
    simp (config := {decide := true}) [subgroupArgs, execute, lea_word_effect, live,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

structure Called (base : Val) (site : CallSite) (s t : Cpu) : Prop where
  pc : t.rip = site.destination base
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  registers : t.regs = s.regs.set .rsp (s.regs.get .rsp - 8#64)
  live : t.ms = none
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (site.link base)

theorem call_effect {base : Val} (site : CallSite) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (target : canonical (site.destination base) = true) :
    Called base site s (step site.instruction s) := by
  have link : s.rip + 5#64 = site.link base := by
    rw [pc]
    cases site <;> simp only [CallSite.link, CallSite.offset, BitVec.add_assoc] <;> rfl
  have next : s.rip + 5#64 + site.displacement = site.destination base := by
    rw [pc]
    cases site <;> simp only [CallSite.destination, CallSite.displacement, CallSite.offset,
      parserBase, subgroupBase, BitVec.add_assoc] <;> rfl
  have enabled := next.symm ▸ target
  rw [CallSite.instruction, direct_call s _ live enabled, next, link]
  refine ⟨rfl, ?_, rfl, live, rfl⟩
  simp [Cpu.push, Cpu.setRip, Cpu.setReg, Size.bytes, Regs.get_set_same]

theorem call_path {adx : Bool} {base : Val} {rights : Authority} (site : CallSite) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (code : loaded (bytes adx) base s)
    (permitted : PermittedAccesses rights s site.instruction [⟨true, s.regs.get .rsp - 8#64, 8⟩]) :
    LinkedReplay (wrapperFamily adx base) rights s
      [(s.rip, site.instruction, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (step site.instruction s) := by
  exact wrapper_step (call_checks adx site) (by cases site <;> decide) pc code
    (.call _) live rfl permitted

#print axioms entry_checks
#print axioms call_checks
#print axioms capture_effect
#print axioms subgroup_args_effect
#print axioms call_effect
#print axioms call_path

end Crypto.BlsG2Decode.X86_64
