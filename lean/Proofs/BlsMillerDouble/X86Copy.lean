import Proofs.BlsMillerDouble.X86Code
import Proofs.BlsMillerDouble.CopyZ
import Proofs.BlsFp12Conjugate.X86Copy

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Crypto.BlsMillerDouble.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsMiller (Layout)
open Crypto.BlsFp12Conjugate (copiedRegion source_word)
open Crypto.BlsFp12Conjugate.X86_64 (src dst Copied copy_word)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

set_option maxRecDepth 10000 in
theorem copy_prefix_z (s : Cpu) (live : s.ms = none)
    (d : (copiedRegion (dst s) 12).Valid) (r : (copiedRegion (src s) 12).Valid)
    (shares : dst s = src s ∨ (copiedRegion (dst s) 12).Disjoint (copiedRegion (src s) 12))
    (n : Nat) (fits : n ≤ 12) :
    Copied s (execute (List.replicate n BlsFp12Conjugate.X86_64.copyWord).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [execute], by simp [execute], by simp [execute], live, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := execute (List.replicate n BlsFp12Conjugate.X86_64.copyWord).flatten s
    have earlier := ih (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, execute_append]
    change Copied s (execute BlsFp12Conjugate.X86_64.copyWord mid) (n + 1)
    obtain ⟨memory, source, target, pc, running, stack, left, right⟩ := copy_word mid earlier.live
    change src (execute BlsFp12Conjugate.X86_64.copyWord mid) = src mid + 8#64 at source
    change dst (execute BlsFp12Conjugate.X86_64.copyWord mid) = dst mid + 8#64 at target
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

def copyArgs : List Instr :=
  [⟨.lea .q .rcx (fromReg .r13 672), 7⟩, ⟨.lea .q .rdx (fromReg .rbp 192), 7⟩]

theorem copy_setup {l : Layout} {s : Cpu} (p : Pointers l s) (live : s.ms = none) :
    let t := execute copyArgs s
    src t = l.work + 672#64 ∧ dst t = l.t + 192#64 ∧ t.mem = s.mem ∧ t.ms = none ∧
    t.rip = s.rip + 14#64 ∧ t.regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [copyArgs, src, dst, execute, lea_reg, live, Regs.get_set_ne,
    Regs.get_set_same, p.work, p.point, BitVec.add_assoc]

theorem copy_effect_z {l : Layout} {s : Cpu} (v : l.Valid) (dbl : l.addition = false)
    (p : Pointers l s) (live : s.ms = none) :
    let t := execute copyZ s
    Finish l false (byteView s.mem) (byteView t.mem) ∧ t.rip = s.rip + 182#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  obtain ⟨source, target, sep⟩ := copy_regions v dbl
  obtain ⟨a,b,mem,run,pc,sp⟩ := copy_setup p live
  have h := copy_prefix_z _ run (by rw [b]; exact target) (by rw [a]; exact source)
    (.inr (by rw [a,b]; exact sep)) 12 (by decide)
  have memory := h.memory
  rw [mem,a,b] at memory
  dsimp only
  rw [copyZ, execute_append]
  refine ⟨copy_finish v memory, ?_, h.stack.trans sp, h.live⟩
  exact h.pc.trans (by rw [pc, BitVec.add_assoc]; rfl)

#print axioms copy_prefix_z
#print axioms copy_setup
#print axioms copy_effect_z

end Crypto.BlsMillerDouble.X86_64
