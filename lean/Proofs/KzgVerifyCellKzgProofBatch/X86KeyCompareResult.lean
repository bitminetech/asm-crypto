import Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompareCode

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
open Blocks (Context Installed)
open Crypto.BlsKeyCacheFill (difference difference_zero)
open Crypto.BlsFpNeg.ARM64 (readWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def first (s : Cpu) := s.regs.get .rsi
def second (s : Cpu) := s.regs.get .rdi
def matchesKey (s : Cpu) : Prop :=
  (readWords (byteView s.mem) (first s)).bytes = (readWords (byteView s.mem) (second s)).bytes

def checked (s : Cpu) := execute code s

structure Check (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base + 392#64
  image : Installed c s
  live : s.ms = none
  can : canonical (c.base + 535#64) = true
  rights : Native.Rights c.auth s code

structure Result (c : Context) (s t : Cpu) : Prop where
  hit : matchesKey s → t.rip = c.base + 535#64
  miss : ¬matchesKey s → t.rip = c.base + 507#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  key : second t = second s
  index : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none

variable {c : Context} {s : Cpu}

private theorem finish (h : Check c s) {t : Cpu} {a b : BitVec 64}
    (k : Compared s t a b
      (difference (readWords (byteView s.mem) (first s)) (readWords (byteView s.mem) (second s)))
      (s.rip + 110#64)) :
    Result c s (execute compareEnd t) := by
  have target : canonical (t.rip + 33#64) = true := by
    rw [k.rip,h.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact h.can
  rw [compare_end _ k.live target]
  have iff : t.regs.get .rax = 0#64 ↔ matchesKey s := by
    rw [k.value]
    exact difference_zero _ _
  refine ⟨?_,?_,k.memory,k.stack,k.current,k.index,k.live⟩
  · intro ok
    simp only [ended,if_pos (iff.mpr ok),k.rip,h.pc,BitVec.add_assoc]
    rfl
  · intro bad
    simp only [ended,if_neg (mt iff.mp bad),k.rip,h.pc,BitVec.add_assoc]
    rfl

theorem Check.result (h : Check c s) : Result c s (checked s) := by
  rw [checked,code,execute_append]
  exact finish h (compare_all s h.live)

#print axioms Check.result
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
