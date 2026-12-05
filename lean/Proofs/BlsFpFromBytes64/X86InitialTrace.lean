import Proofs.BlsFpFromBytes64.X86InitialPath
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFpFromBytes64.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses
  caller_enter_public PublicRegisters checkPublicFragment public_fragment)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state
  execute_append leaWord lea_word_effect saveWord save_word_effect)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rdi = t.regs.get .rdi
  input : s.regs.get .rsi = t.regs.get .rsi
  link : s.mem.readSize .q (link s).base = t.mem.readSize .q (link t).base

private theorem capture_public {s t : Cpu} (same : SamePublic s t) (sa : s.ms = none) (tb : t.ms = none) :
    observations capture s = observations capture t := by
  let moved := Crypto.Poly1305.X86_64.move .rbx .rdi
  have shape : capture = callerEnter 152#64 7 ++ [moved] := by decide +kernel
  rw [shape, observations_append, observations_append, caller_enter_public 152#64 7 same.pc same.stack sa tb,
    caller_enter_execution _ _ _ sa, caller_enter_execution _ _ _ tb]
  have pc : (enteredCaller s 152#64 7).rip = (enteredCaller t 152#64 7).rip := by
    rw [(entered_caller_state s 152#64 7).2.1, (entered_caller_state t 152#64 7).2.1, same.pc]
  change _ ++ [((enteredCaller s 152#64 7).rip, moved, [])] =
    _ ++ [((enteredCaller t 152#64 7).rip, moved, [])]
  rw [pc]

private theorem limb_public (s t : Cpu) (i : Fin 8) (same : PublicRegisters [.rsp, .rsi] s t)
    (sa : s.ms = none) (tb : t.ms = none) :
    observations (loadLimb i) s = observations (loadLimb i) t := by
  have check : (loadLimb i).all (fun i => (Crypto.Kzg.FrFromDigest.X86_64.wrapperShape i.op).isSome) = true := by
    fin_cases i <;> decide +kernel
  rw [← observe_as_ctr _ _ check (observe_limb s i sa), ← observe_as_ctr _ _ check (observe_limb t i tb)]
  rw [same.pc]
  simp only [operandData, same.values .rsi (by decide), same.values .rsp (by decide)]

private theorem load_public {s t : Cpu} (n : Nat) (fits : n ≤ 8)
    (same : PublicRegisters [.rsp, .rsi] s t) (sa : s.ms = none) (tb : t.ms = none) :
    observations ((List.range n).flatMap loadLimb) s = observations ((List.range n).flatMap loadLimb) t ∧
      PublicRegisters [.rsp, .rsi] (operandsAfter s n) (operandsAfter t n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    obtain ⟨front, mid⟩ := ih (by omega)
    have left := (operands_live s n).trans sa
    have right := (operands_live t n).trans tb
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      observations_append, observations_append, front]
    have obs := limb_public (operandsAfter s n) (operandsAfter t n) ⟨n, by omega⟩ mid left right
    refine ⟨?_, ?_⟩
    · rw [show execute ((List.range n).flatMap loadLimb) s = operandsAfter s n from staged_limbs_effect s _ sa,
        show execute ((List.range n).flatMap loadLimb) t = operandsAfter t n from staged_limbs_effect t _ tb, obs]
    · rw [operands_next, operands_next]
      refine ⟨?_, ?_⟩
      · simp only [stagedLimb, Crypto.Kzg.FrFromDigest.X86_64.stagedWord, mid.pc]
      · intro r member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · rw [staged_limb_stack, staged_limb_stack, mid.values _ (by decide)]
        · rw [staged_limb_source, staged_limb_source, mid.values _ (by decide)]

private theorem zero_slot_public {s t : Cpu} (pc : s.rip = t.rip)
    (ptr : s.regs.get .rcx = t.regs.get .rcx) (sa : s.ms = none) (tb : t.ms = none) :
    observations zeroSlot s = observations zeroSlot t := by
  change observations [saveWord .rcx 0 .rax 3, leaWord .rcx .rcx 8 4] s =
    observations [saveWord .rcx 0 .rax 3, leaWord .rcx .rcx 8 4] t
  simp only [observations, save_word_effect _ _ _ _ _ sa, save_word_effect _ _ _ _ _ tb]
  simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, saveWord, leaWord, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, pc, ptr]

private theorem zero_repeat_public {s t : Cpu} (n : Nat) (pc : s.rip = t.rip)
    (ptr : s.regs.get .rcx = t.regs.get .rcx) (sa : s.ms = none) (tb : t.ms = none) :
    observations (zeroSlots n) s = observations (zeroSlots n) t ∧
      (execute (zeroSlots n) s).rip = (execute (zeroSlots n) t).rip ∧
      (execute (zeroSlots n) s).regs.get .rcx = (execute (zeroSlots n) t).regs.get .rcx ∧
      (execute (zeroSlots n) s).ms = none ∧ (execute (zeroSlots n) t).ms = none := by
  induction n with
  | zero => exact ⟨rfl, pc, ptr, sa, tb⟩
  | succ n ih =>
    obtain ⟨head, pc', ptr', ls, lt⟩ := ih
    have last := zero_slot_public pc' ptr' ls lt
    rw [zeroSlots, observations_append, observations_append, head, last, execute_append, execute_append,
      zero_step_effect _ ls, zero_step_effect _ lt]
    exact ⟨rfl, congrArg (· + 7#64) pc',
      by simp only [zeroStep, Regs.get_set_same, ptr'], ls, lt⟩

private theorem zero_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (sa : s.ms = none) (tb : t.ms = none) :
    observations clearUpper s = observations clearUpper t := by
  have seed := (public_fragment (known := []) ⟨pc, by simp⟩
    (show checkPublicFragment [] zeroSeed = true by decide +kernel) (seed_pointer s sa).2 (seed_pointer t tb).2)
  have ptr : (execute zeroSeed s).regs.get .rcx = (execute zeroSeed t).regs.get .rcx := by
    rw [(seed_pointer s sa).1, (seed_pointer t tb).1, sp]
  have later := zero_repeat_public 4 seed.2.pc ptr (seed_pointer s sa).2 (seed_pointer t tb).2
  change observations (zeroSeed ++ zeroSlots 4) s = observations (zeroSeed ++ zeroSlots 4) t
  rw [observations_append, observations_append, seed.1, later.1]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem initialized_trace_public {s t : Cpu} (same : SamePublic s t) (sa : s.ms = none) (tb : t.ms = none) :
    observations (capture ++ loadInput) s = observations (capture ++ loadInput) t := by
  rw [observations_append, observations_append, capture_public same sa tb, capture_effect _ sa, capture_effect _ tb]
  have mid : PublicRegisters [.rsp, .rsi] (captured s) (captured t) := by
    refine ⟨by rw [captured_pc, captured_pc, same.pc], ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [captured_stack, captured_stack, same.stack]
    · rw [captured_source, captured_source, same.input]
  have sc : (captured s).ms = none := sa
  have tc : (captured t).ms = none := tb
  have limbs := load_public 8 (by decide) mid sc tc
  have tail := zero_public limbs.2.pc (limbs.2.values _ (by decide))
    ((operands_live (captured s) 8).trans sc) ((operands_live (captured t) 8).trans tc)
  rw [loadInput, observations_append, observations_append, limbs.1,
    show execute ((List.range 8).flatMap loadLimb) (captured s) = operandsAfter (captured s) 8 from
      staged_limbs_effect (captured s) _ sc,
    show execute ((List.range 8).flatMap loadLimb) (captured t) = operandsAfter (captured t) 8 from
      staged_limbs_effect (captured t) _ tc, tail]

end Crypto.BlsFpFromBytes64.X86_64
