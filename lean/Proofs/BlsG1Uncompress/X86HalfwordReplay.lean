import Proofs.BlsG1Uncompress.X86Fragments

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte)

def scanHalfword : Instr := ⟨.movx .zero .d .w .rcx (.mem (fromReg .rbx 2)), 4⟩

theorem halfword_instruction : instructionAt 0x46 = some scanHalfword := by decide +kernel

theorem halfword_observation (s : Cpu) :
    Crypto.BlsFpNeg.X86_64.localAccesses s scanHalfword =
      some [⟨false, s.regs.get .rbx + 2#64, 2⟩] := by
  simp [scanHalfword, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg]

theorem halfword_effect (s : Cpu) (live : s.ms = none) :
    step scanHalfword s = {s with
      regs := s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx)
        (Value.zext .w (s.mem.readSize .w (s.regs.get .rbx + 2#64))))
      rip := s.rip + 4#64} := by
  rw [scanHalfword, step_movx_memsrc .zero .d .w .rcx _ live rfl]
  simp [Ea.addr, Ea.offset, fromReg, Cpu.readMem]

theorem halfword_overlay (s : Cpu) (m : Mem) (live : s.ms = none)
    (agree : ReadsAgree [⟨false, s.regs.get .rbx + 2#64, 2⟩] s.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte [⟨false, s.regs.get .rbx + 2#64, 2⟩] true p) ∧
      (step scanHalfword s).mem = effect.apply s.mem ∧
      step scanHalfword {s with mem := m} = {step scanHalfword s with mem := effect.apply m} := by
  have bytes (i : Nat) (inside : i < 2) :
      m.read (s.regs.get .rbx + 2#64 + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.get .rbx + 2#64 + BitVec.ofNat 64 i) :=
    agree _ ⟨_, List.mem_singleton.mpr rfl, rfl, i, inside, rfl⟩
  have read : m.readSize .w (s.regs.get .rbx + 2#64) = s.mem.readSize .w (s.regs.get .rbx + 2#64) :=
    Mem.readN_congr _ _ _ _ bytes
  refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩
  · rw [halfword_effect s live]; rfl
  · rw [halfword_effect {s with mem := m} live, halfword_effect s live]
    simp only [read, MemoryEffect.apply]

theorem halfword_platform (s : Cpu) (live : s.ms = none) :
    Crypto.X86_64.platformState (step scanHalfword s) = Crypto.X86_64.platformState s := by
  rw [halfword_effect s live]
  rfl

end Crypto.BlsG1Uncompress.X86_64
