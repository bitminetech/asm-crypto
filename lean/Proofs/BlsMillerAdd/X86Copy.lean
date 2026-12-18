import Proofs.BlsMillerAdd.X86Loop
import Proofs.BlsMillerAdd.Transfers

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3900000

namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.BlsMiller (Layout)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (move move_effect immediate immediate_effect)

def afterQ (s : Cpu) := copyRounds (execute copyQ s) 24
def afterT (s : Cpu) := copyRounds (execute copyT s) 36

structure Started (l : Layout) (s t : Cpu) (src dst : Val) (n : Nat) (width : Val) : Prop where
  pointers : Pointers l t
  source : t.regs.get .rsi = src
  target : t.regs.get .rdi = dst
  count : t.regs.get .rcx = BitVec.ofNat 64 n
  memory : t.mem = s.mem
  pc : t.rip = s.rip + width
  live : t.ms = none

variable {l : Layout} {s : Cpu}

theorem q_setup (p : Pointers l s) (live : s.ms = none) :
    Started l s (execute copyQ s) l.q l.work 24 11#64 := by
  have shape : copyQ = [move .rsi .r12, move .rdi .r14, immediate .rcx 24#64] := rfl
  have setCount (t : Cpu) (run : t.ms = none) := immediate_effect t .rcx 24#64 (by decide) run
  rw [shape]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) [execute, move_effect, setCount, live, Regs.get_set_ne, Regs.get_set_same,
      p.point, p.affine, p.scalar, p.line, p.work, p.sp, BitVec.add_assoc]

theorem t_setup (p : Pointers l s) (live : s.ms = none) :
    Started l s (execute copyT s) l.t (l.work + 288#64) 36 15#64 := by
  have shape : copyT = [move .rsi .rbp, ptr .rdi .r14 288, immediate .rcx 36#64] := rfl
  have setCount (t : Cpu) (run : t.ms = none) := immediate_effect t .rcx 36#64 (by decide) run
  rw [shape]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) [execute, move_effect, ptr, lea_reg, setCount, live, Regs.get_set_ne, Regs.get_set_same,
      p.point, p.affine, p.scalar, p.line, p.work, p.sp, BitVec.add_assoc]

theorem transfer_done {t : Cpu} {src dst width : Val} {n : Nat} (init : Started l s t src dst n width)
    (size : n = 24 ∨ n = 36) (target : canonical (s.rip + width) = true)
    (regions : (copiedRegion src n).Valid ∧ (copiedRegion dst n).Valid ∧
      (copiedRegion dst n).Disjoint (copiedRegion src n)) :
    byteView (copyRounds t n).mem = copyWords (byteView s.mem) dst src n ∧
    Pointers l (copyRounds t n) ∧ (copyRounds t n).rip = s.rip + (width + 18#64) ∧
    (copyRounds t n).ms = none := by
  have h := copy_rounds t n size init.count init.live (by rw [init.pc]; exact target)
    (by rw [init.target]; exact regions.2.1) (by rw [init.source]; exact regions.1)
    (by rw [init.source,init.target]; exact regions.2.2) n (Nat.le_refl _)
  refine ⟨?_, ⟨?_,?_,?_,?_,?_,?_⟩, ?_, h.live⟩
  · rw [h.memory,init.memory,init.source,init.target]
  · exact (h.kept .rbp (by decide) (by decide) (by decide) (by decide)).trans init.pointers.point
  · exact (h.kept .r12 (by decide) (by decide) (by decide) (by decide)).trans init.pointers.affine
  · exact (h.kept .r13 (by decide) (by decide) (by decide) (by decide)).trans init.pointers.scalar
  · exact (h.kept .rbx (by decide) (by decide) (by decide) (by decide)).trans init.pointers.line
  · exact (h.kept .r14 (by decide) (by decide) (by decide) (by decide)).trans init.pointers.work
  · exact (h.kept .rsp (by decide) (by decide) (by decide) (by decide)).trans init.pointers.sp
  · rw [h.pc,if_pos rfl,init.pc,BitVec.add_assoc]

theorem q_effect (v : l.Valid) (add : l.addition = true) (p : Pointers l s)
    (live : s.ms = none) (target : canonical (s.rip + 11#64) = true) :
    byteView (afterQ s).mem = copyWords (byteView s.mem) l.work l.q 24 ∧
    Pointers l (afterQ s) ∧ (afterQ s).rip = s.rip + 29#64 ∧ (afterQ s).ms = none :=
  transfer_done (q_setup p live) (.inl rfl) target (q_regions v add)

theorem t_effect (v : l.Valid) (p : Pointers l s)
    (live : s.ms = none) (target : canonical (s.rip + 15#64) = true) :
    byteView (afterT s).mem = copyWords (byteView s.mem) (l.work + 288#64) l.t 36 ∧
    Pointers l (afterT s) ∧ (afterT s).rip = s.rip + 33#64 ∧ (afterT s).ms = none :=
  transfer_done (t_setup p live) (.inr rfl) target (t_regions v)

#print axioms q_setup
#print axioms t_setup
#print axioms transfer_done
#print axioms q_effect
#print axioms t_effect

end Crypto.BlsMillerAdd.X86_64
