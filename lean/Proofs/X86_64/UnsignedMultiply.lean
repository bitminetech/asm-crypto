import Proofs.X86_64.MemoryEffect
import Proofs.Poly1305.Multiply

namespace Crypto.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305 (mulWords radix)


theorem unsigned_product (a b : Val) : Value.mulPair .q a b = mulWords a b := by
  refine Prod.ext ?_ ?_
  · apply BitVec.eq_of_toNat_eq
    simp [Value.mulPair, Value.uval, mulWords, radix, Size.bits]
  · simp [Value.mulPair, Value.uval, mulWords, radix, Size.bits]

def mulOperand (source : Operand) (len : Nat) : Instr := ⟨.muldiv .mul .q source, len⟩

theorem step_multiply (s : Cpu) (source : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : source.locked = false) :
    step (mulOperand source len) s =
      let a := s.regs.get .rax
      let nextPC := s.rip + BitVec.ofNat 64 len
      let b := s.readOperand .q nextPC source
      let (p, h) := mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair
        .q p h).setRip nextPC := by
  simp [mulOperand, step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.getReg, unsigned_product, Cpu.undefBit]

theorem step_multiply_memory (s : Cpu) (ea : Ea) (len : Nat) (live : s.ms = none)
    (unlocked : (Operand.mem ea).locked = false) :
    step (mulOperand (.mem ea) len) s =
      let a := s.regs.get .rax
      let nextPC := s.rip + BitVec.ofNat 64 len
      let b := s.mem.readSize .q (ea.addr s nextPC)
      let (p, h) := mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair
        .q p h).setRip nextPC := by
  rw [step_multiply _ _ _ live unlocked]
  rfl

theorem memory_multiply_overlay (s : Cpu) (memory : Mem) (ea : Ea) (len : Nat)
    (live : s.ms = none) (unlocked : (Operand.mem ea).locked = false)
    (same : ReadsAgree [⟨false, ea.addr s (s.rip + BitVec.ofNat 64 len), 8⟩] s.mem memory) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p →
      ObservedByte [⟨false, ea.addr s (s.rip + BitVec.ofNat 64 len), 8⟩] true p) ∧
      (step (mulOperand (.mem ea) len) s).mem = effect.apply s.mem ∧
      step (mulOperand (.mem ea) len) {s with mem := memory} =
        {step (mulOperand (.mem ea) len) s with mem := effect.apply memory} := by
  let address := ea.addr s (s.rip + BitVec.ofNat 64 len)
  have bytes (i : Nat) (inside : i < 8) :
      memory.read (address + BitVec.ofNat 64 i) = s.mem.read (address + BitVec.ofNat 64 i) :=
    same _ ⟨_, List.mem_singleton.mpr rfl, rfl, i, inside, rfl⟩
  have read : memory.readSize .q address = s.mem.readSize .q address :=
    Mem.readN_congr _ _ _ _ bytes
  refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩
  · rw [step_multiply_memory _ _ _ live unlocked]
    rfl
  · rw [step_multiply_memory ({s with mem := memory} : Cpu) _ _ live unlocked,
      step_multiply_memory s _ _ live unlocked]
    dsimp only
    change
      ((let a := s.regs.get .rax
        let b := memory.readSize .q address
        let (p, h) := mulWords a b
        let (sf, t) := ({s with mem := memory} : Cpu).undefBit
        let (zf, t) := t.undefBit
        let (af, t) := t.undefBit
        let (pf, t) := t.undefBit
        ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair
          .q p h).setRip (s.rip + BitVec.ofNat 64 len))) = _
    rw [read]
    rfl

end Crypto.X86_64
