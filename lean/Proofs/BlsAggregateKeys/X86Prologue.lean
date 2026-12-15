import Proofs.BlsAggregateKeys.X86Entry

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView savedReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append callerEnter enteredCaller
  caller_enter_execution entered_caller_state callerStack caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (saveRegister returnSlots returnCode popInstruction pop_step restoreSlot
  releaseFrame release_step saveSlots pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory
  restored_stack_and_link restored_register restored_status restored_live)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)
set_option maxRecDepth 19000
set_option maxHeartbeats 2000000


open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved parentTrace observes_eq parent_trace_append)
open Crypto.Poly1305.X86_64 (move leaWord move_effect lea_word_effect)

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change DataGrants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

open Crypto.BlsG1Add.Standard.X86_64 (ReadWord)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

private theorem pointers_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (lo : ReadWord a (s.regs.get .rdi + 8#64))
    (hi : ReadWord a (s.regs.get .rdi + 16#64)) :
    DataGrants a [move .rbx .rdi,move .rbp .rsi,loadWord .r12 .rbx 8 4,loadWord .r13 .rbx 16 4] s := by
  refine ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,?_⟩
  simp (config := {decide := true}) only [move_effect,live,load_word_effect,Regs.get_set_ne,Regs.get_set_same]
  refine ⟨⟨[⟨false,s.regs.get .rdi + 8#64,8⟩],?_,?_⟩,⟨[⟨false,s.regs.get .rdi + 16#64,8⟩],?_,?_⟩,trivial⟩
  · simp (config := {decide := true}) [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,loadWord,
      Crypto.ChaCha20.X86_64.fromReg,Regs.get_set_ne,Regs.get_set_same]
  · intro e he p hp
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨j,hj,rfl⟩ := hp
    exact lo j hj
  · rw [load_word_effect _ _ _ _ _ rfl]
    simp (config := {decide := true}) [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,loadWord,
      Crypto.ChaCha20.X86_64.fromReg,Regs.get_set_ne,Regs.get_set_same]
  · intro e he p hp
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨j,hj,rfl⟩ := hp
    exact hi j hj

theorem capture_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p)
    (lo : ReadWord a (listBase s + 8#64)) (hi : ReadWord a (listBase s + 16#64)) :
    DataGrants a capture s := by
  rw [capture_bytes,data_grants_append,initial,data_grants_append,caller_enter_execution _ _ _ live]
  obtain ⟨alive,atMoves,registers,memory⟩ := entered_caller_state s 440#64 7
  refine ⟨⟨?_,pointers_grants a _ (alive.trans live) ?_ ?_⟩,⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩
  case refine_2 => simp (config := {decide := true}) only [registers,Regs.get_set_ne];exact lo
  case refine_3 => simp (config := {decide := true}) only [registers,Regs.get_set_ne];exact hi
  rw [callerEnter,data_grants_append]
  refine ⟨push_grants _ _ _ live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩
  intro i fits j byte aligned
  change i < 48 at fits
  have tight : i ≤ 40 := by omega
  have address : s.regs.get .rsp-BitVec.ofNat 64 (i+8)+BitVec.ofNat 64 j =
      (entrySaved s).base+BitVec.ofNat 64 (40 - i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [entrySaved,savedBase,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
    omega
  rw [address]
  apply write
  exact caller_region_contains_offset _ valid _ (by change 40 - i + j < 48; omega)

end Crypto.BlsAggregateKeys.X86_64
