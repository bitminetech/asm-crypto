import Proofs.BlsFp12CyclotomicPow.X86Entry
import Proofs.BlsFp12CyclotomicPow.X86Copy
import Proofs.BlsFp12CyclotomicPow.ARMZeroSeedMemory
import Proofs.HKDFSHA256.X86ExpandSeedCode

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)

theorem positive_args (s : Cpu) (live : s.ms = none) :
    execute [positiveLoad, outAddress] s =
      {s with regs := (s.regs.set .rcx (s.regs.get .rbp)).set .rdx (s.regs.get .rbx), rip := s.rip + 7#64} := by
  simp (config := {decide := true}) [execute, positiveLoad, outAddress, step, Cpu.stopped, live,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Cpu.getReg, BitVec.add_assoc, Regs.get_set_ne]

theorem positive_seed (s : Cpu) (live : s.ms = none)
    (srcValid : (copiedRegion (s.regs.get .rbp) 72).Valid)
    (dstValid : (copiedRegion (s.regs.get .rbx) 72).Valid)
    (apart : (copiedRegion (s.regs.get .rbx) 72).Disjoint (copiedRegion (s.regs.get .rbp) 72)) :
    let out := execute initPositive s
    byteView out.mem = copyWords (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rbp) 72 ∧
      out.rip = s.rip + 1015#64 ∧ out.ms = none := by
  let mid := execute [positiveLoad, outAddress] s
  have args := positive_args s live
  have source : src mid = s.regs.get .rbp := by
    change (execute _ s).regs.get .rcx = _
    rw [args]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have target : dst mid = s.regs.get .rbx := by
    change (execute _ s).regs.get .rdx = _
    rw [args]
    simp
  have pc : mid.rip = s.rip + 7#64 := congrArg Cpu.rip args
  have memory : mid.mem = s.mem := by change (execute _ s).mem = _; rw [args]
  have fits : mid.ms = none := by change (execute _ s).ms = _; rw [args]; exact live
  have result := copy_prefix mid fits 72 (by rw [target]; exact dstValid) (by rw [source]; exact srcValid)
    (.inr (by rw [target, source]; exact apart)) 72 (by decide)
  rw [initPositive, execute_append]
  refine ⟨?_, ?_, result.live⟩
  · rw [result.memory, source, target, memory]
  · rw [result.pc, pc, BitVec.add_assoc]
    rfl

theorem copy_one_effect (s : Cpu) (i : Nat) (live : s.ms = none) :
    let off := BitVec.ofNat 64 (8 * i)
    let width := if i = 0 then 3 else 4
    execute (copyOneWord i) s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rcx + off)),
              mem := s.mem.writeSize .q (s.regs.get .rdx + off) (s.mem.readSize .q (s.regs.get .rcx + off)),
              rip := s.rip + BitVec.ofNat 64 (2 * width)} := by
  dsimp only
  let off := BitVec.ofNat 64 (8 * i)
  let width := if i = 0 then 3 else 4
  let mid := {s with
    regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rcx + off))
    rip := s.rip + BitVec.ofNat 64 width}
  have load : step (loadWord .rax .rcx off width) s = mid := by
    simp [loadWord, Crypto.ChaCha20.X86_64.fromReg, X86.step, Cpu.stopped, live,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
      Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, mid]
  have store : step (saveWord .rdx off .rax width) mid =
      {mid with
        mem := mid.mem.writeSize .q (mid.regs.get .rdx + off) (mid.regs.get .rax)
        rip := mid.rip + BitVec.ofNat 64 width} :=
    Crypto.HKDFSHA256.X86_64.store_reg mid .rdx .rax off width live
  change step (saveWord .rdx off .rax width) (step (loadWord .rax .rcx off width) s) = _
  rw [load, store]
  have unchanged : mid.regs.get .rdx = s.regs.get .rdx := by
    simp (config := {decide := true}) [mid, Regs.get_set_ne]
  have loaded : mid.regs.get .rax = s.mem.readSize .q (s.regs.get .rcx + off) := by simp [mid]
  simp only [unchanged, loaded]
  congr 1
  change s.rip + BitVec.ofNat 64 width + BitVec.ofNat 64 width = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.two_mul]

theorem copy_six_prefix (s : Cpu) (live : s.ms = none)
    (targetValid : (copiedRegion (dst s) 6).Valid) (sourceValid : (copiedRegion (src s) 6).Valid)
    (apart : (copiedRegion (dst s) 6).Disjoint (copiedRegion (src s) 6))
    (n : Nat) (bound : n ≤ 6) :
    let out := execute ((List.range n).map copyOneWord).flatten s
    byteView out.mem = copyWords (byteView s.mem) (dst s) (src s) n ∧
      src out = src s ∧ dst out = dst s ∧ out.ms = none := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, live⟩
  | succ n ih =>
    let mid := execute ((List.range n).map copyOneWord).flatten s
    have h := ih (by omega)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change let out := execute (copyOneWord n) mid; _
    have next := copy_one_effect mid n h.2.2.2
    rw [next]
    refine ⟨?_, ?_, ?_, h.2.2.2⟩
    · rw [byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (dst mid + _) ((byteView mid.mem).read64 (src mid + _)) = _
      rw [h.1, h.2.1, h.2.2.1]
      rw [source_word _ _ _ _ _ _ targetValid sourceValid (.inr apart) (Nat.le_refl _) (by omega)]
      rfl
    · simpa (config := {decide := true}) [src, Regs.get_set_ne] using h.2.1
    · simpa (config := {decide := true}) [dst, Regs.get_set_ne] using h.2.2.1

end Crypto.BlsFp12CyclotomicPow.X86_64
