import Proofs.KzgTrustedSetupOfBytes.ARMState

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (setup setupLog setup_linked setup_effect header)


def Headers (l : Layout v) (a : State) :=
  ∀ c : Series, a.mem.canRead ((c.source l).area.base+8#64) 8 = true

theorem Registers.setup (h : Registers l fast a s) (c : Series) :
    Registers l fast a (Wrapper.setup c s) := by
  cases c <;> exact ⟨h.lagrange,h.monomial,h.second,h.output,h.sp,h.live,h.fixed.trans ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩⟩

theorem Enter.setup (p : Entry l base a) (h : Enter l base fast a s c) :
    Loop l base fast a (Wrapper.setup c s) c 0 := by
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
    · cases c <;> rfl
    · have eq : (Wrapper.setup c s).readReg64 .x23 = header c s + s.mem.read64 (header c s + 8#64) := by
        cases c <;> rfl
      rw [eq,r.header]
      exact payload
    · intro ne
      cases c
      · contradiction
      all_goals
        change s.readReg64 .x22 + _ = _
        rw [r.output]

theorem Enter.linked (p : Entry l base a) (d : Headers l a) (h : Enter l base fast a s c) :
    LinkedExecution (imageAt base) s (setupLog c s) (Wrapper.setup c s) := by
  have u := h.progress.effect

  apply setup_linked _ _ h.pc h.progress.regs.live (p.image _ u)
  rw [h.progress.regs.header]
  exact u.access.reads _ _ (d c)

theorem Enter.pair (p : Entry l base a) (q : Entry l base b) (d : Headers l a) (g : Headers l b)
    (sp : a.sp = b.sp) (h : Enter l base fast a s c) (j : Enter l base fast b t c) :
    ∃ e : List InstructionObservation, e.length ≤ 5 ∧ LinkedExecution (imageAt base) s e (Wrapper.setup c s) ∧
      LinkedExecution (imageAt base) t e (Wrapper.setup c t) := by

  have same : s.sp = t.sp := by
    rw [h.progress.regs.sp,j.progress.regs.sp]
    simp only [stack,Stack.body,sp]

  have eq : setupLog c s = setupLog c t := by
    unfold setupLog
    rw [h.pc,j.pc,h.progress.regs.header,j.progress.regs.header,same]
  refine ⟨_,?_,h.linked p d,by rw [eq];exact j.linked q g⟩
  cases c <;> simp [setupLog,Crypto.BlsExpandMessageXmd.ARM64.observations]

#print axioms Registers.setup
#print axioms Enter.setup
#print axioms Enter.linked
#print axioms Enter.pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
