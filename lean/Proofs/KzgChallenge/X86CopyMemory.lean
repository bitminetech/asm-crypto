import Proofs.KzgChallenge.X86Copy
import Proofs.HMACSHA256.X86Program

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86
open Crypto.X86_64 (MemoryEffect ObservedByte ReadsAgree)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (copyByte copyByte_empty copyByte_step localAccesses)

/-- The byte move's address observations are independent of the direction.
The core ABI fixes DF to clear for the actual challenge copy loop. -/
private theorem copy_backward (s : Cpu) (live : s.ms = none) (direction : s.flags.df = true)
    (count : s.regs.get .rcx ≠ 0#64) :
    X86.step copyByte s = { s with
      regs := (((s.regs.set .rsi (s.regs.get .rsi - 1#64)).set .rdi
        (s.regs.get .rdi - 1#64)).set .rcx (s.regs.get .rcx - 1#64))
      mem := s.mem.write (s.regs.get .rdi) (s.mem.read (s.regs.get .rsi)) } := by
  have readByte (m : Mem) (p : Val) : m.readSize .b p = (m.read p).setWidth 64 := by
    simp [Mem.readSize, Mem.readN, Size.bytes]
  have writeByte (m : Mem) (p : Val) (v : BitVec 8) :
      m.writeSize .b p (v.setWidth 64) = m.write p v := by
    simp [Mem.writeSize, Mem.writeN, Size.bytes, BitVec.setWidth_setWidth_of_le]
  simp (config := {decide := true}) [copyByte, X86.step, Cpu.stopped, Cpu.setRip, live, count,
    RepPrefix.terminates, stringIter, direction, Size.bytes, Cpu.readMem, Cpu.writeMem,
    Cpu.setReg, Value.writeView, readByte, writeByte, BitVec.sub_eq_add_neg]

theorem repeat_memory_effect (s : Cpu) (other : Mem) (accesses : List DataAccess)
    (live : s.ms = none) (observed : localAccesses s copyByte = some accesses)
    (reads : ReadsAgree accesses s.mem other) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte accesses true p) ∧
      (step copyByte s).mem = effect.apply s.mem ∧
      step copyByte {s with mem := other} = {(step copyByte s) with mem := effect.apply other} := by
  by_cases empty : s.regs.get .rcx = 0#64
  · rw [copyByte_empty s live empty, copyByte_empty {s with mem := other} live empty]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  have observedRead : other.read (s.regs.get .rsi) = s.mem.read (s.regs.get .rsi) := by
    apply reads
    simp only [localAccesses, copyByte, if_neg empty, Option.some.injEq] at observed
    subst accesses
    exact ⟨⟨false, s.regs.get .rsi, 1⟩, by simp, rfl, 0, by change 0 < 1; decide, by simp⟩
  let effect := MemoryEffect.write .b (s.regs.get .rdi) ((s.mem.read (s.regs.get .rsi)).setWidth 64)
  have writes (m : Mem) : effect.apply m = m.write (s.regs.get .rdi) (s.mem.read (s.regs.get .rsi)) := by
    simp [effect, MemoryEffect.apply, Mem.writeSize, Mem.writeN, Size.bytes, BitVec.setWidth_setWidth_of_le]
  refine ⟨effect, ?_, ?_, ?_⟩
  · intro p hit
    simp only [localAccesses, copyByte, if_neg empty, Option.some.injEq] at observed
    subst accesses
    exact ⟨⟨true, s.regs.get .rdi, 1⟩, by simp, rfl, hit⟩
  · cases direction : s.flags.df
    · rw [copyByte_step _ live direction empty]
      exact (writes _).symm
    · rw [copy_backward _ live direction empty]
      exact (writes _).symm
  · cases direction : s.flags.df
    · rw [copyByte_step s live direction empty, copyByte_step {s with mem := other} live direction empty]
      simp only [writes, observedRead]
    · rw [copy_backward s live direction empty, copy_backward {s with mem := other} live direction empty]
      simp only [writes, observedRead]

theorem repeat_platform (s : Cpu) (live : s.ms = none) :
    Crypto.X86_64.platformState (step copyByte s) = Crypto.X86_64.platformState s := by
  by_cases empty : s.regs.get .rcx = 0#64
  · rw [copyByte_empty _ live empty]
    rfl
  cases direction : s.flags.df
  · rw [copyByte_step _ live direction empty]
    rfl
  · rw [copy_backward _ live direction empty]
    rfl

end Crypto.Kzg.Challenge.X86_64
