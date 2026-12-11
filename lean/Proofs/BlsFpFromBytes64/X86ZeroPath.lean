import Proofs.BlsFpFromBytes64.X86OperandPath

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.Kzg.FrFromDigest.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect saveWord save_word_effect execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

private theorem seed_grants (a : Authority) (s : Cpu) : DataGrants a zeroSeed s :=
  ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩

theorem seed_pointer (s : Cpu) (live : s.ms = none) :
    (execute zeroSeed s).regs.get .rcx = s.regs.get .rsp + 64#64 ∧
      (execute zeroSeed s).ms = none := by
  let mid := step (leaWord .rcx .rsp 64 5) s
  change (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ mid).regs.get .rcx = _ ∧
    (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ mid).ms = none
  have ok : mid.ms = none := by unfold mid; rw [lea_word_effect _ _ _ _ _ live]; exact live
  rw [step_xor_reg_reg _ _ _ ok]
  simp only [Cpu.setReg, Value.writeView, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rcx)]
  change mid.regs.get .rcx = _ ∧ mid.ms = none
  refine ⟨?_, ok⟩
  unfold mid
  rw [lea_word_effect _ _ _ _ _ live]
  rw [Regs.get_set_same]
  rfl

private theorem zero_slot_grants {a : Authority} {s : Cpu}
    (grant : Crypto.BlsFpMul.X86_64.DataPermitted a ⟨true, s.regs.get .rcx, 8⟩) :
    DataGrants a zeroSlot s := by
  refine ⟨⟨[⟨true, s.regs.get .rcx, 8⟩], ?_, ?_⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      saveWord, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset]
  · rintro _ part
    obtain rfl := List.mem_singleton.mp part
    exact grant

def zeroAfter (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => zeroStep (zeroAfter s n)

theorem zero_after_ptr (s : Cpu) (count : Nat) :
    (zeroAfter s count).regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 (8 * count) := by
  induction count with
  | zero => simp [zeroAfter]
  | succ n ih =>
    simp only [zeroAfter, zeroStep, Regs.get_set_same, ih, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

theorem zero_after_live (s : Cpu) (count : Nat) :
    (zeroAfter s count).ms = s.ms := by
  induction count with
  | zero => rfl
  | succ n ih => exact ih

def zeroSlots : Nat → List Instr
  | 0 => []
  | n + 1 => zeroSlots n ++ zeroSlot

private theorem zero_slots_effect (s : Cpu) (count : Nat) (live : s.ms = none) :
    execute (zeroSlots count) s = zeroAfter s count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [zeroSlots, execute_append, ih, zero_step_effect _ ((zero_after_live s n).trans live)]
    rfl

set_option maxRecDepth 12000 in
theorem clear_grants {base : Val} (c : Invocation profile base) (s : Cpu)
    (live : s.ms = none) (sp : s.regs.get .rsp = (localArea c.cpu).base) :
    DataGrants c.authority clearUpper s := by
  have shape : clearUpper = zeroSeed ++ zeroSlots 4 := rfl
  rw [shape, grants_append]
  refine ⟨seed_grants c.authority s, ?_⟩
  let seed := execute zeroSeed s
  have pointer : seed.regs.get .rcx = (localArea c.cpu).base + 64#64 := by
    rw [show seed.regs.get .rcx = _ from (seed_pointer s live).1, sp]
  have granted (n : Nat) (fit : n < 4) :
      Crypto.BlsFpMul.X86_64.DataPermitted c.authority ⟨true, (zeroAfter seed n).regs.get .rcx, 8⟩ := by
    rw [zero_after_ptr, pointer, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 by rfl, ← BitVec.ofNat_add]
    exact write_window (local_valid c) (local_write c) _ _ (by change _ ≤ 144; omega)
  have seedLive : seed.ms = none := (seed_pointer s live).2
  have remaining (n : Nat) (fit : n ≤ 4) : DataGrants c.authority (zeroSlots n) seed := by
    induction n with
    | zero => exact trivial
    | succ n ih =>
      rw [zeroSlots, grants_append, zero_slots_effect _ _ seedLive]
      exact ⟨ih (by omega), zero_slot_grants (granted n (by omega))⟩
  exact remaining 4 (by decide)

end Crypto.BlsFpFromBytes64.X86_64
