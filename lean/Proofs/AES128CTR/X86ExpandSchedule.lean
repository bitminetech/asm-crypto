import Proofs.AES128CTR.X86ScheduleLoop
import Proofs.AES128CTR.X86ExpandInitial

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32)

private theorem read_word_pair (m : Arm64.Memory) (p : BitVec 64) :
    m.read64 p = m.read32 (p + 4#64) ++ m.read32 p := by
  simp only [Arm64.Memory.read64, Arm64.Memory.read32, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  generalize m.read8 (p + 7#64) = a, m.read8 (p + 6#64) = b, m.read8 (p + 5#64) = c, m.read8 (p + 4#64) = d
  generalize m.read8 (p + 3#64) = e, m.read8 (p + 2#64) = f, m.read8 (p + 1#64) = g, m.read8 p = h
  calc
    a ++ b ++ c ++ d ++ e ++ f ++ g ++ h = (a ++ b ++ c ++ d ++ e ++ f) ++ (g ++ h) := BitVec.append_assoc
    _ = (a ++ b ++ c ++ d ++ e) ++ (f ++ (g ++ h)) := BitVec.append_assoc
    _ = (a ++ b ++ c ++ d) ++ (e ++ (f ++ (g ++ h))) := BitVec.append_assoc
    _ = (a ++ b ++ c ++ d) ++ (e ++ f ++ (g ++ h)) := congrArg ((a ++ b ++ c ++ d) ++ ·) BitVec.append_assoc'
    _ = _ := congrArg ((a ++ b ++ c ++ d) ++ ·) BitVec.append_assoc'

theorem schedule_source_ref (s : Cpu) (key : AES128Key)
    (words : ∀ i : Fin 44, rawWord s i.val = (expandWords key).getD i.val 0) (r : Fin 11) :
    scheduleSource s r = roundWords (expandWords key) r := by
  funext lane
  let first := 4 * r.val + 2 * (lane.val % 2)
  have fit : first + 1 < 44 := by dsimp only [first]; have := r.isLt; omega
  have low : scheduleSourceAddress s r lane = rawWordAddress s first := by
    unfold scheduleSourceAddress rawWordAddress first
    rw [show 16 * r.val + 8 * (lane.val % 2) = 4 * (4 * r.val + 2 * (lane.val % 2)) by omega]
  have high : rawWordAddress s first + 4#64 = rawWordAddress s (first + 1) := by
    unfold rawWordAddress
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 4 = 4#64 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  unfold scheduleSource roundWords
  rw [low, byteView_read64, read_word_pair, high, ← byteView_read32, ← byteView_read32]
  exact congrArg₂ (· ++ ·) (words ⟨first + 1, fit⟩) (words ⟨first, by omega⟩)

theorem schedule_reset_effect (s : Cpu) (live : s.ms = none) :
    let out := step scheduleIndexReset s
    out.regs = s.regs.set .r12 0#64 ∧ out.mem = s.mem ∧ out.rip = s.rip + 3#64 ∧ out.ms = none := by
  dsimp only
  rw [scheduleIndexReset, step_xor_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, live]

end Crypto.AES128CTR.X86_64
