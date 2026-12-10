import Proofs.BlsG1Add.X86ADXFront

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state move move_effect)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory frame_saved_outside saveSlots)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def setImmediate (dst : GPR) (value : Val) (width : Nat) : Instr :=
  ⟨.mov .d (.reg dst) (.imm value),width⟩

theorem set_immediate (s : Cpu) (dst : GPR) (value : Val) (width : Nat) (live : s.ms = none) :
    step (setImmediate dst value width) s =
      {s with
        regs := s.regs.set dst (Value.trunc .d value)
        rip := s.rip+BitVec.ofNat 64 width} := by
  simp [setImmediate,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    wellFormed2,Operand.isMem,Op.lockIllegal,Operand.locked,Value.writeView]

def selectorEnter : List Instr :=
  callerEnter 8#64 4 ++ [move .rbx .rdi,move .rbp .rsi,⟨.lea .q .r12 (fromReg .rdx 576#64),7⟩,move .r13 .rdx,setImmediate .r15 1#64 6]

theorem selector_enter_code : checkSelector 0 selectorEnter = true := by decide +kernel

def selectorEntered (s : Cpu) := execute selectorEnter s

structure SelectorEntry (s t : Cpu) : Prop where
  memory : t.mem = pushedMemory s 6
  first : t.regs.get .rbx = s.regs.get .rdi
  second : t.regs.get .rbp = s.regs.get .rsi
  output : t.regs.get .r12 = s.regs.get .rdx+576#64
  work : t.regs.get .r13 = s.regs.get .rdx
  stack : t.regs.get .rsp = s.regs.get .rsp-56#64
  one : t.regs.get .r15 = 1#64
  pc : t.rip = s.rip+36#64
  live : t.ms = none

private def copyParameters : List Instr :=
  [move .rbx .rdi,move .rbp .rsi,⟨.lea .q .r12 (fromReg .rdx 576#64),7⟩,move .r13 .rdx,setImmediate .r15 1#64 6]

private theorem copy_parameters (s : Cpu) (live : s.ms = none) :
    execute copyParameters s =
      {s with
        regs := ((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set
          .r12 (s.regs.get .rdx+576#64)).set .r13 (s.regs.get .rdx)).set .r15 1#64
        rip := s.rip+22#64} := by
  simp (config := {decide := true}) [copyParameters,execute,move_effect,lea_reg,set_immediate,live,Regs.get_set_ne,BitVec.add_assoc,show Value.trunc .d 1#64 = 1#64 from rfl]

theorem selector_entry (s : Cpu) (live : s.ms = none) : SelectorEntry s (selectorEntered s) := by
  change SelectorEntry s (execute (callerEnter 8#64 4 ++ copyParameters) s)
  rw [Crypto.Poly1305.X86_64.execute_append,caller_enter_execution _ _ _ live]
  obtain ⟨running, pc, regs, mem⟩ := entered_caller_state s 8#64 4
  rw [copy_parameters _ (running.trans live)]
  constructor <;>
    simp (config := {decide := true}) [regs,mem,pc,running,live,Regs.get_set_same,Regs.get_set_ne,
      callerStack,BitVec.sub_sub,BitVec.add_assoc]

def selectorSaved (s : Cpu) : Region := ⟨savedBase s,48⟩

theorem selector_saved_slice {base : Val} (c : Invocation base) {s : Cpu}
    (front : SelectArrival c s) : selectorSaved s = BlsFp12Conjugate.slice (layout c.cpu).spill 8 48 := by
  simp only [selectorSaved,savedBase,front.stack,layout,BlsFp12Conjugate.slice]
  congr 1
  bv_omega

theorem selector_saved_valid {base : Val} (c : Invocation base) {s : Cpu}
    (front : SelectArrival c s) : (selectorSaved s).Valid := by
  rw [selector_saved_slice c front]
  exact BlsFp12Conjugate.slice_valid _ _ _ (spill_valid c) (by change 56 ≤ 64; decide) (by decide)

theorem selector_saved_inside {base : Val} (c : Invocation base) {s : Cpu}
    (front : SelectArrival c s) (p : Val) (hit : (selectorSaved s).Contains p) :
    (layout c.cpu).spill.Contains p := by
  rw [selector_saved_slice c front] at hit
  exact BlsFp12Conjugate.slice_inside _ _ _ (spill_valid c) (by change 56 ≤ 64; decide) (by decide) _ hit

theorem selector_entry_outside {base : Val} (c : Invocation base) {s : Cpu} (front : SelectArrival c s)
    (p : Val) (away : ¬(selectorSaved s).Contains p) : (selectorEntered s).mem.read p = s.mem.read p := by
  rw [(selector_entry s front.live).memory,← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p
    (Crypto.ARM64.Imported.caller_outside_delta _ (selector_saved_valid c front) p away)

private theorem entry_grants {base : Val} (c : Invocation base) {s : Cpu} (atStart : SelectArrival c s) :
    DataGrants c.authority selectorEnter s := by
  rw [selectorEnter,data_grants_append,callerEnter,data_grants_append]
  refine ⟨⟨push_grants _ _ _ atStart.live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩,?_⟩
  · intro i hi j hj _
    dsimp
    have width : i < 48 := hi
    have address : s.regs.get .rsp - BitVec.ofNat 64 (i+8) + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (592-i+j) := by
      rw [atStart.stack]
      apply BitVec.eq_of_toNat_eq
      simp only [layout,stackRegion,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
      omega
    rw [address]
    exact c.writeStack _ (caller_region_contains_offset _ c.stackValid _ (by change _ < 1384; omega))
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem entry_path {base : Val} (c : Invocation base) {s : Cpu} (atStart : SelectArrival c s) :
    ∃ events, LinkedReplay (family base) c.authority s events (selectorEntered s) ∧
      events.length = selectorEnter.length ∧ events = wrapperEvents selectorEnter s := by
  exact selector_replay selector_enter_code (by simpa using atStart.pc) (atStart.placed.images .selector)
    (c.codeRights .selector) (entry_grants c atStart) (selector_entry s atStart.live).live

end Crypto.BlsG1Add.Standard.X86_64.ADX
