import Proofs.BlsFp2Mul.X86Call
import Proofs.BlsFp12Conjugate.X86Copy

namespace Crypto.BlsFp2Mul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.BlsFp12Conjugate.X86_64 (copy_word copyWord Copied src dst)

set_option maxRecDepth 10000 in
theorem copy_six (s : Cpu) (live : s.ms = none)
    (d : (copiedRegion (dst s) 6).Valid) (r : (copiedRegion (src s) 6).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) 6).Disjoint (copiedRegion (src s) 6))
    (n : Nat) (fits : n ≤ 6) :
    Copied s (execute (List.replicate n copyWord).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], by simp [execute], by simp [execute], live, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have earlier := ih (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change Copied s (execute copyWord mid) (n + 1)
    obtain ⟨memory, source, target, pc, running, stack, left, right⟩ := copy_word mid earlier.live
    change src (execute copyWord mid) = src mid + 8#64 at source
    change dst (execute copyWord mid) = dst mid + 8#64 at target
    refine ⟨?_, ?_, ?_, ?_, running, stack.trans earlier.stack, left.trans earlier.dstSaved,
      right.trans earlier.srcSaved⟩
    · rw [memory, byteView_write64, byteView_read64]
      change (byteView mid.mem).write64 (dst mid) ((byteView mid.mem).read64 (src mid)) = _
      rw [earlier.source, earlier.target, earlier.memory]
      rw [source_word _ _ _ _ _ _ d r shares (Nat.le_refl _) (by omega)]
      rfl
    · rw [pc, earlier.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [source, earlier.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [target, earlier.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]


def setupCopy : List Instr :=
  [address .rcx .rsp 96 5, address .rdx .rbx 48 4]

theorem copy_layout (s : Cpu) (live : s.ms = none) :
    let t := execute setupCopy s
    src t = s.regs.get .rsp + 96#64 ∧
    dst t = s.regs.get .rbx + 48#64 ∧
    t.rip = s.rip + 9#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.mem = s.mem ∧ t.ms = none := by
  simp (config := {decide := true}) [setupCopy, address, src, dst, execute, lea_reg,
    Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]

theorem exact_copy : outputCopy = setupCopy ++ (List.replicate 6 copyWord).flatten := rfl

end Crypto.BlsFp2Mul.X86_64
