import Proofs.BlsFpPow.X86StandardSeedCode

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

theorem relative_effect (s : Cpu) (dst : GPR) (d : Val) (live : s.ms = none) :
    step ⟨.lea .q dst (relative d), 7⟩ s = { s with
      regs := s.regs.set dst (s.rip + 7#64 + d), rip := s.rip + 7#64 } := by
  rw [step_lea _ _ _ live rfl]
  simp [Value.writeView_q, relative, Ea.offset, BitVec.add_comm]

structure CopyPointers (s t : Cpu) (src dst : Val) (length : Nat) : Prop where
  source : t.regs.get .rcx = src
  destination : t.regs.get .rdx = dst
  other : ∀ r, r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  active : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 length

theorem one_pointer_effect (s : Cpu) (accelerated : Bool) (base : Val) (off size : Nat)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 off)
 :
    CopyPointers s (execute (onePointers accelerated off size) s) (oneAddress accelerated base)
      (s.regs.get .rsp + BitVec.ofNat 64 size) (7 + if size = 0 then 4 else 5) := by
  let literal : Cpu := { s with
    regs := s.regs.set .rcx (s.rip + 7#64 + BitVec.ofInt 64 ((if accelerated then Crypto.BlsFpPow.Standard.x86ADXOneDelta else Crypto.BlsFpPow.Standard.x86OneDelta) - Int.ofNat (off + 7)))
    rip := s.rip + 7#64 }
  have first := relative_effect s .rcx (BitVec.ofInt 64 ((if accelerated then Crypto.BlsFpPow.Standard.x86ADXOneDelta else Crypto.BlsFpPow.Standard.x86OneDelta) - Int.ofNat (off + 7))) live
  have second := lea_word_effect literal .rdx .rsp (BitVec.ofNat 64 size)
    (if size = 0 then 4 else 5) live
  change CopyPointers s (step (leaWord .rdx .rsp _ _) (step ⟨.lea .q .rcx (relative _), 7⟩ s)) _ _ _
  rw [show step ⟨.lea .q .rcx (relative (BitVec.ofInt 64 ((if accelerated then Crypto.BlsFpPow.Standard.x86ADXOneDelta else Crypto.BlsFpPow.Standard.x86OneDelta) - Int.ofNat (off + 7)))), 7⟩ s = literal from first, second]
  constructor
  · simp only [literal, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_same]
    rw [oneAddress, pc]
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, show BitVec.ofInt 64 (Int.ofNat (off + 7)) = BitVec.ofNat 64 (off + 7) from BitVec.ofInt_natCast 64 _, BitVec.ofNat_add]
    bv_omega
  · simp [literal, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
  · intro r rcx rdx
    simp [literal, Regs.get_set_ne _ _ _ _ rcx.symm, Regs.get_set_ne _ _ _ _ rdx.symm]
  · rfl
  · exact live
  · change s.rip + 7#64 + BitVec.ofNat 64 (if size = 0 then 4 else 5) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]


theorem input_pointer_effect (s : Cpu) (live : s.ms = none) :
    CopyPointers s (execute inputPointers s) (s.regs.get .rdi) (s.regs.get .rsp + 96#64) 8 := by
  let input : Cpu := { s with regs := s.regs.set .rcx (s.regs.get .rdi + 0#64), rip := s.rip + 3#64 }
  have first : step (leaWord .rcx .rdi 0#64 3) s = input := lea_word_effect _ _ _ _ _ live
  have second := lea_word_effect input .rdx .rsp 96#64 5 live
  change CopyPointers s (step (leaWord .rdx .rsp 96#64 5) (step (leaWord .rcx .rdi 0#64 3) s)) _ _ _
  rw [first, second]
  constructor
  · simp [input, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_same]
  · simp [input, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp), Regs.get_set_same]
  · intro r rcx rdx
    simp [input, Regs.get_set_ne _ _ _ _ rcx.symm, Regs.get_set_ne _ _ _ _ rdx.symm]
  · rfl
  · exact live
  · change s.rip + 3#64 + 5#64 = s.rip + 8#64
    rw [BitVec.add_assoc]
    rfl

end Crypto.BlsFpPow.X86_64.Standard
