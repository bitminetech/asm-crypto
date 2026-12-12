import Proofs.KzgRootsOfUnity.Qualified.X86Prelude
import Proofs.KzgFrPow.WordLayout

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrPow (limb ExponentWords)

def loadedExponent (base : Val) (s : Cpu) : Cpu :=
  { s with
    regs := (((s.regs.set .r8 (s.mem.readSize .q (poolAddress base))).set .r9
      (s.mem.readSize .q (poolAddress base + 8#64))).set .r10
      (s.mem.readSize .q (poolAddress base + 16#64))).set .r11
      (s.mem.readSize .q (poolAddress base + 24#64))
    rip := s.rip + 28#64 }

set_option maxRecDepth 8192 in
theorem load_exponent {base : Val} {s : Cpu}
    (site : s.rip = base + 0x18#64) (live : s.ms = none) :
    execute exponentLoads s = loadedExponent base s := by
  simp only [exponentLoads, execute, List.foldl_cons, List.foldl_nil]
  rw [load_effect _ .r8 0x18 0 base live site (by decide +kernel)]
  rw [load_effect _ .r9 0x1f 8 base (by exact live) (by
    change s.rip + 7#64 = _
    rw [site, BitVec.add_assoc]
    rfl) (by decide +kernel)]
  rw [load_effect _ .r10 0x26 16 base (by exact live) (by
    change s.rip + 7#64 + 7#64 = _
    simp only [site, BitVec.add_assoc]
    rfl) (by decide +kernel)]
  rw [load_effect _ .r11 0x2d 24 base (by exact live) (by
    change s.rip + 7#64 + 7#64 + 7#64 = _
    simp only [site, BitVec.add_assoc]
    rfl) (by decide +kernel)]
  simp [loadedExponent, BitVec.add_assoc]

def storeExponentWords (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  (((s.mem.writeSize .q sp (s.regs.get .r8)).writeSize .q (sp + 8#64) (s.regs.get .r9)).writeSize
     .q (sp + 16#64) (s.regs.get .r10)).writeSize .q (sp + 24#64) (s.regs.get .r11)

theorem store_exponent (s : Cpu) (live : s.ms = none) :
    execute exponentStores s = { s with mem := storeExponentWords s, rip := s.rip + 19#64 } := by
  simp only [exponentStores, execute, List.foldl_cons, List.foldl_nil]
  rw [store_effect s .r8 0 4 live]
  rw [store_effect _ .r9 8 5 (by exact live)]
  rw [store_effect _ .r10 16 5 (by exact live)]
  rw [store_effect _ .r11 24 5 (by exact live)]
  simp [storeExponentWords, BitVec.add_assoc]

def shiftedWord (s : Cpu) (i : Fin 4) : Val :=
  ([GPR.r8, GPR.r9, GPR.r10, GPR.r11].map s.regs.get)[i.val]'(by simpa using i.isLt)

theorem exponent_word_register (s : Cpu) (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32)
    (count : s.regs.get .rcx = BitVec.ofNat 64 k) (live : s.ms = none)
    (w0 : s.regs.get .r8 = limb modulusMinusOne 0) (w1 : s.regs.get .r9 = limb modulusMinusOne 1)
    (w2 : s.regs.get .r10 = limb modulusMinusOne 2) (w3 : s.regs.get .r11 = limb modulusMinusOne 3)
    (i : Fin 4) :
    shiftedWord (afterExponentShift s) i = (ExponentWords.ofNat (exponent (2 ^ k))).word i.val := by
  obtain ⟨first, second, third, last, _, _, _⟩ := exponent_shift_words s k positive small count live
  change shiftedWord (afterExponentShift s) i = limb (exponent (2 ^ k)) i.val
  rw [exponent_word i.val k positive small]
  have valid := i.isLt
  obtain ⟨j, fit⟩ := i
  interval_cases j
  · change (afterExponentShift s).regs.get .r8 = _
    rw [first, w0, w1]
  · change (afterExponentShift s).regs.get .r9 = _
    rw [second, w1, w2]
  · change (afterExponentShift s).regs.get .r10 = _
    rw [third, w2, w3]
  · change (afterExponentShift s).regs.get .r11 = _
    rw [last, w3, show 3 + 1 = (4 : Nat) from rfl, modulus_top_zero]
    simp [shiftWindow]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
