import Proofs.HMACSHA256.X86RepeatTrace
import Proofs.HMACSHA256.X86ProfileRanges

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)

theorem profile_copy_fetched_observes {base : Val} {authority : Authority} {r : Routine} {off count : Nat}
    (s : Cpu)
    (decoded : decodeAt r off = some copyByte)
    (bounds : off < 2 ^ 64 ∧ off + 2 ≤ r.image.size)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (loaded : r.Loaded (base) s.mem.read)
    (text : ∀ i < r.image.size, ¬ authority.writable (base + BitVec.ofNat 64 i))
    (fetch : ∀ p, DataByte ⟨false, s.rip, 2⟩ p → canonical p = true ∧ authority.executable p)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length : s.regs.get .rcx = BitVec.ofNat 64 count) (bound : count < 2 ^ 64)
    (separated : ∀ j < count,
      count ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - s.regs.get .rdi).toNat)
    (read : ∀ j < count, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rsi + BitVec.ofNat 64 j))
    (write : ∀ j < count, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 j)) :
    ProfileRoutineSteps r base authority s (copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) count)
      (copySteps s (count + 1)) := by
  have pref := copySteps_prefix s count
  have completed (j : Nat) (hj : j ≤ count) := pref j live direction length bound separated hj
  refine profile_repeat_executes (copySteps s) (copyData (s.regs.get .rsi) (s.regs.get .rdi) count)
    rfl (fun _ _ => rfl) ?_ (fun j hj => (completed j hj).rip) (fun j hj => (completed j hj).live)
    (fun j hj => (completed j hj).flags.symm ▸ direction) pc (.copy rfl)
    ⟨bounds.1, by decide, bounds.2⟩ decoded loaded text fetch ?_
  · intro j hj
    have p := completed j hj
    have empty := counter_eq_zero p.remaining bound hj
    by_cases active : j < count
    · have nz : (copySteps s j).regs.get .rcx ≠ 0#64 := fun h => empty.mp h active
      simp only [localAccesses, copyByte, copyData, if_neg nz, if_pos active, p.source, p.dest]
    · have eq := empty.mpr active
      simp only [localAccesses, copyByte, copyData, if_pos eq, if_neg active]
  · intro j _ a seen p hit
    by_cases active : j < count
    · simp only [copyData, if_pos active, List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with h | h <;> subst a
      · rw [data_byte_single hit]; exact read j active
      · rw [data_byte_single hit]; exact write j active
    · simp [copyData, active] at seen

theorem profile_clear_fetched_observes {r : Routine} {base : Val} {authority : Authority} (s : Cpu)
    (decoded : decodeAt r 0x1e = some storeWord) (fits : 0x1e + 3 ≤ r.image.size)
    (pc : s.rip = base + 0x1e#64)
    (loaded : r.Loaded base s.mem.read)
    (text : ∀ i < r.image.size, ¬ authority.writable (base + BitVec.ofNat 64 i))
    (fetch : ∀ p, DataByte ⟨false, s.rip, 3⟩ p → canonical p = true ∧ authority.executable p)
    (live : s.ms = none) (direction : s.flags.df = false)
    (length : s.regs.get .rcx = 8#64) (zero : s.regs.get .rax = 0#64)
    (write : ∀ j < 64, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdi + BitVec.ofNat 64 j)) :
    ProfileRoutineSteps r base authority s (clearKeyEvents s.rip (s.regs.get .rdi)) (storeSteps s 9) := by
  have pref (j : Nat) (hj : j ≤ 8) := zero_prefix s j hj live direction length zero
  refine profile_repeat_executes (off := 0x1e) (count := 8) (storeSteps s) (clearKeyData (s.regs.get .rdi))
    rfl (fun _ _ => rfl) ?_ (fun j hj => (pref j hj).rip) (fun j hj => (pref j hj).live)
    (fun j hj => (pref j hj).flags.symm ▸ direction) pc (.clear rfl)
    ⟨by decide, by decide, fits⟩ decoded loaded text fetch ?_
  · intro j hj
    have p := pref j hj
    have empty := counter_eq_zero p.count (by decide) hj
    by_cases active : j < 8
    · have nz : (storeSteps s j).regs.get .rcx ≠ 0#64 := fun h => empty.mp h active
      simp only [localAccesses, storeWord, clearKeyData, if_neg nz, if_pos active, p.dest]
    · have eq := empty.mpr active
      simp only [localAccesses, storeWord, clearKeyData, if_pos eq, if_neg active]
  · intro j _ a present p seen
    by_cases active : j < 8
    · simp only [clearKeyData, if_pos active, List.mem_singleton] at present
      subst a
      obtain ⟨i, hi, rfl⟩ := seen
      change i < 8 at hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact write _ (by omega)
    · simp [clearKeyData, active] at present

end Crypto.HMACSHA256.X86_64
