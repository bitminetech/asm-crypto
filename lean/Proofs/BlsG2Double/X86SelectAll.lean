import Proofs.BlsG2Double.X86Select
import Proofs.BlsG1Double.SelectMemory
import Proofs.X86_64.Memory64

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86
open Crypto.BlsG1Double (selectMemory later_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)

def computed (s : Cpu) := s.regs.get .rsp+96#64

def words (n : Nat) : List Instr := ((List.range n).map selectWord).flatten

theorem words_succ (n : Nat) : words (n+1) = words n ++ selectWord n := by
  simp [words, List.range_succ]

def width (n : Nat) := ((words n).map Instr.len).sum

theorem width_succ (n : Nat) : width (n+1) = width n + ((selectWord n).map Instr.len).sum := by
  simp [width, words_succ]

structure SelectionSlots (s : Cpu) : Prop where
  out : (copiedRegion (s.regs.get .rbx) 36).Valid
  input : (copiedRegion (s.regs.get .rbp) 36).Valid
  work : (copiedRegion (computed s) 36).Valid
  aliases : s.regs.get .rbx = s.regs.get .rbp ∨
    (copiedRegion (s.regs.get .rbx) 36).Disjoint (copiedRegion (s.regs.get .rbp) 36)
  separate : (copiedRegion (s.regs.get .rbx) 36).Disjoint (copiedRegion (computed s) 36)

structure Selected (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = selectMemory (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rbp) (computed s) s.flags.zf n
  pc : t.rip = s.rip + BitVec.ofNat 64 (width n)
  live : t.ms = none
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  work : t.regs.get .rsp = s.regs.get .rsp
  flag : t.flags.zf = s.flags.zf

theorem select_all (s : Cpu) (running : s.ms = none) (slots : SelectionSlots s) (n : Nat) (fits : n ≤ 36) :
    Selected s (execute (words n) s) n := by
  induction n with
  | zero => exact ⟨rfl,(BitVec.add_zero _).symm,running,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    let before := execute (words n) s
    have prior : Selected s before n := ih (by omega)
    have next := select_effect n before prior.live
    let values := BlsG1Double.selectWord (byteView s.mem) (s.regs.get .rbp) (computed s) s.flags.zf
    have input := later_read (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rbp) values
      n n 36 slots.out slots.input slots.aliases (Nat.le_refl _) (by omega)
    have work := later_read (byteView s.mem) (s.regs.get .rbx) (computed s) values
      n n 36 slots.out slots.work (.inr slots.separate) (Nat.le_refl _) (by omega)
    rw [words_succ,execute_append]
    refine ⟨?_, ?_, next.live, (next.kept .rbp (by decide) (by decide)).trans prior.input,
      (next.kept .rbx (by decide) (by decide)).trans prior.output,
      (next.kept .rsp (by decide) (by decide)).trans prior.work, next.flag.trans prior.flag⟩
    · change byteView (execute (selectWord n) before).mem = _
      rw [next.memory, prior.input, prior.output, prior.work, prior.flag, byteView_write64,
        show s.regs.get .rsp + BitVec.ofNat 64 (96+8*n) = computed s + BitVec.ofNat 64 (8*n) by
          rw [computed,BitVec.ofNat_add,BitVec.add_assoc],
        byteView_read64, byteView_read64, prior.memory, selectMemory, input, work]
      unfold selectMemory
      rw [writeWords]
      cases s.flags.zf <;> rfl
    · rw [next.pc,prior.pc,width_succ,BitVec.ofNat_add,BitVec.add_assoc]

end Crypto.BlsG2Double.X86_64
