import Proofs.AES128GCMAD.X86Resources
import Proofs.AES128GCMAE.X86Return

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.AES128GCMAE.X86_64 (wrapperEnter wrapperStack wrapper_saved_base saved_address callStack outputBuffer returnSlot)
open Crypto.HMACSHA256.X86_64 (saveSlots savedBase returnSlots returnCode popInstruction pop_step restoreSlot release_step releaseFrame)
open Crypto.X86_64 (DataByte dataAccesses operandAccess)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state push_grants DataPermitted
  Readable move_effect immediate_effect loadWord load_word_effect)
open Crypto.AES128CTR.X86_64 (DataGrants ctrAccesses data_grants_append data_read_of_region)

theorem only_access {a : Authority} {action : DataAccess} (rights : DataPermitted a action) :
    ∀ e ∈ [action], ∀ p, DataByte e p → canonical p = true ∧ (if e.write then a.writable p else a.readable p) := by
  intro e member
  obtain rfl := List.mem_singleton.mp member
  exact rights

private theorem enter_grants {base : Val} (call : Invocation base) : DataGrants call.authority (callerEnter 824#64 7) call.cpu := by
  apply DataGrants.of_scalar (by decide +kernel)
  rw [callerEnter, Crypto.Poly1305.X86_64.data_grants_append]
  refine ⟨push_grants _ _ _ call.live ?_, ⟨⟨[], rfl, by simp⟩, True.intro⟩⟩
  intro i hi j hj _
  change i < 48 at hi
  have addr : call.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
      (callStack call.cpu).base + BitVec.ofNat 64 (1528 - i + j) := by
    change _ = call.cpu.regs.get .rsp - 1536#64 + BitVec.ofNat 64 (1528 - i + j)
    have split : BitVec.ofNat 64 (1528 - i) = 1536#64 - BitVec.ofNat 64 (i + 8) := by
      rw [show 1528 - i = 1536 - (i + 8) by omega,
        ← BitVec.ofNat_sub_ofNat_of_le (w := 64) 1536 (i + 8) (by omega) (by omega)]
    rw [BitVec.ofNat_add (n := 64) (x := 1528 - i) (y := j), split, ← BitVec.add_assoc (call.cpu.regs.get .rsp - 1536#64),
      BitVec.sub_eq_add_neg (1536#64), ← BitVec.add_assoc _ (1536#64), BitVec.sub_add_cancel,
      ← BitVec.sub_eq_add_neg]
  rw [addr]
  exact call.stackAccess.write _ (caller_region_contains_offset _ call.stackAccess.valid _ (by change 1528 - i + j < 1536; omega))

set_option maxRecDepth 9500 in
set_option maxHeartbeats 2900000 in
private theorem header_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (input : DataPermitted a ⟨false, s.regs.get .rdx + 16#64, 8⟩) : DataGrants a inputHeader s := by
  simp only [inputHeader, DataGrants]
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨_, ?_, only_access input⟩, True.intro⟩
  rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live), move_effect _ .r12 .rdx (by exact live),
    move_effect _ .r13 .rcx (by exact live), move_effect _ .r14 .r8 (by exact live), immediate_effect _ .rax 3#64 rfl (by exact live)]
  simp (config := {decide := true}) [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    loadWord, fromReg, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, BitVec.add_comm]

theorem entry_grants {base : Val} (call : Invocation base) :
    DataGrants call.authority (callerEnter 824#64 7 ++ inputHeader) call.cpu := by
  rw [data_grants_append]
  refine ⟨enter_grants call, ?_⟩
  change DataGrants call.authority inputHeader (wrapperEnter call.cpu)
  have prep := caller_enter_execution call.cpu 824#64 7 call.live
  obtain ⟨status, _, regs, _⟩ := entered_caller_state call.cpu 824#64 7
  have openedLive := (congrArg Cpu.ms prep).trans (status.trans call.live)
  have openedRegs : (wrapperEnter call.cpu).regs = call.cpu.regs.set .rsp (wrapperStack call.cpu) :=
    (congrArg Cpu.regs prep).trans regs
  apply header_grants _ _ openedLive
  change DataPermitted call.authority ⟨false, (wrapperEnter call.cpu).regs.get .rdx + 16#64, 8⟩
  rw [openedRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)]
  exact data_read_of_region _ _ call.inputAccess.valid call.inputAccess.read 16 8 (input_header call)

set_option maxRecDepth 8000 in
theorem capacity_grants {base : Val} (call : Invocation base) (s : Cpu) (live : s.ms = none)
    (target : s.regs.get .r14 = call.cpu.regs.get .r8) : DataGrants call.authority outputHeader s := by
  simp only [outputHeader, DataGrants]
  have grant : DataPermitted call.authority ⟨false, call.cpu.regs.get .r8, 8⟩ := by
    simpa only [outputBuffer, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      data_read_of_region _ _ call.outputAccess.valid call.outputAccess.read 0 8 call.headers
  refine ⟨⟨[], rfl, by simp⟩, ⟨_, ?_, only_access grant⟩, trivial⟩
  rw [immediate_effect _ .rax 1#64 rfl live]
  simp (config := {decide := true}) [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
    loadWord, fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, target]

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1), Readable a (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have read (p : Val) (fits : ∀ i < 8, Readable a (p + BitVec.ofNat 64 i)) : DataPermitted a ⟨false, p, 8⟩ := by
    rintro _ ⟨i, hi, rfl⟩
    exact fits i hi
  induction slots generalizing s with
  | nil => exact ⟨⟨_, rfl, only_access (read _ (fun i hi => bytes i (by simpa using hi)))⟩, trivial⟩
  | cons slot tail ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨_, rfl, only_access (read _ (fun i hi => bytes i (by simp; omega)))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

set_option maxRecDepth 9500 in
theorem return_grants {base : Val} (call : Invocation base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) : DataGrants call.authority (returnCode 824#64 7) s := by
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants _ _ returnSlots (by exact live) (by decide +kernel)
  intro i hi
  have atSaved : (releaseFrame s 824#64 7).regs.get .rsp = savedBase call.cpu := by
    rw [releaseFrame, Regs.get_set_same, stack, wrapper_saved_base]
  rw [atSaved]
  change i < 56 at hi
  by_cases within : i < 48
  · rw [saved_address, BitVec.add_assoc, ← show BitVec.ofNat 64 1488 = 1488#64 from rfl, ← BitVec.ofNat_add]
    exact call.stackAccess.read _ (caller_region_contains_offset _ call.stackAccess.valid _ (by change 1488 + i < 1536; omega))
  · have link : savedBase call.cpu + 48#64 = (returnSlot call.cpu).base := BitVec.sub_add_cancel _ _
    have shift : BitVec.ofNat 64 i = 48#64 + BitVec.ofNat 64 (i - 48) := by
      rw [← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
    rw [shift, ← BitVec.add_assoc, link]
    exact call.returnAccess.read _ (caller_region_contains_offset _ call.returnAccess.valid _ (by change i - 48 < 8; omega))

end Crypto.AES128GCMAD.X86_64
