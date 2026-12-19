import Proofs.KzgTrustedSetupOfBytes.RISCVState

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (setup setupLog setup_linked setup_effect header)


def Headers (l : Layout v) (a : CPU) :=
  ∀ c : Series, (Access.read ((c.source l).area.base+8#64) .double).permitted a.mem = true

theorem Registers.setup (h : Registers l a s) (c : Series) :
    Registers l a (Wrapper.setup c s) := by
  obtain ⟨r1,r2,r3,r4,sp,gp,tp⟩ := h
  cases c <;> constructor
  all_goals try constructor
  all_goals simp (config := {decide := true}) [Wrapper.setup,CPU.reg,CPU.put] at r1 r2 r3 r4 sp gp tp ⊢
  all_goals assumption

theorem Enter.setup (p : Entry l base a) (h : Enter l base a s c) :
    Loop l base a (Wrapper.setup c s) c 0 := by
  have r := h.progress.regs
  have payload := c.payload_eq (h.progress.contents p)
  have pos : (Wrapper.setup c s).pc = s.pc + BitVec.ofNat 64 (loopPC c - setupPC c) := by
    rfl
  have mem : memory (Wrapper.setup c s) = memory s := by
    cases c <;> rfl
  refine ⟨?_,⟨r.setup c,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc,if_pos c.length_bound.1]
    cases c <;> rfl
  · rw [mem]; exact h.progress.saved
  · rw [mem]; exact h.progress.effect
  · rw [mem,Nat.add_zero]; exact h.progress.points

  · refine ⟨?_,?_,?_⟩
    · cases c <;> simp (config := {decide := true}) [Wrapper.setup,CPU.reg,CPU.put]
    · have eq : (Wrapper.setup c s).reg 21 = s.mem.read64 (header c s + 8#64) + header c s := by
        cases c <;> simp (config := {decide := true}) [Wrapper.setup,CPU.reg,CPU.put]
      rw [eq,r.header,BitVec.add_comm]
      exact payload
    · intro ne
      have eq : (Wrapper.setup c s).reg 23 = s.reg 20 + BitVec.ofNat 64 c.bias := by
        cases c
        · contradiction
        all_goals simp (config := {decide := true}) [Wrapper.setup,CPU.reg,CPU.put]
      rw [eq,r.output]

theorem Enter.linked (p : Entry l base a) (d : Headers l a) (h : Enter l base a s c) :
    Replay base s (setupLog c s) (Wrapper.setup c s) := by
  have u := h.progress.effect

  apply setup_linked _ _ h.pc (p.image _ u) (p.code _ u)
  rw [h.progress.regs.header]
  exact retained_access u.access _ (d c)

theorem Enter.pair (p : Entry l base a) (q : Entry l base b) (d : Headers l a) (g : Headers l b)
    (h : Enter l base a s c) (j : Enter l base b t c) :
    ∃ e : List (List Access), e.length ≤ 5 ∧ Replay base s e (Wrapper.setup c s) ∧
      Replay base t e (Wrapper.setup c t) := by

  have eq : setupLog c s = setupLog c t := by
    unfold setupLog
    rw [h.pc,j.pc,h.progress.regs.header,j.progress.regs.header]
  refine ⟨_,?_,h.linked p d,by rw [eq];exact j.linked q g⟩
  cases c <;> simp [setupLog]

#print axioms Registers.setup
#print axioms Enter.setup
#print axioms Enter.linked
#print axioms Enter.pair

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
