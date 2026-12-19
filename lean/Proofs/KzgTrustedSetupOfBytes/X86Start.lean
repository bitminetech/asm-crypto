import Proofs.KzgTrustedSetupOfBytes.X86State

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (setup setupLog setup_linked setup_effect header)


def Headers (l : Layout v) (auth : Authority) :=
  ∀ (c : Series) p, DataByte (rd ((c.source l).area.base+8#64)) p →
    canonical p = true ∧ auth.readable p

theorem Registers.setup (h : Registers l a s) (c : Series) :
    Registers l a (Wrapper.setup c s) := by
  obtain ⟨regs,_,_,live⟩ := setup_effect c s h.live
  refine ⟨?_,?_,?_,?_,?_,live⟩
  all_goals rw [regs]
  all_goals simp (config := {decide := true}) [Regs.get_set_ne,h.lagrange,h.monomial,h.second,h.output,h.sp]

theorem Enter.setup (p : Entry l base fast auth a) (h : Enter l base a s c) :
    Loop l base a (Wrapper.setup c s) c 0 := by
  have r := h.progress.regs
  have payload := c.payload_eq (h.progress.contents p)
  have pos : (Wrapper.setup c s).rip = s.rip + BitVec.ofNat 64 (loopPC c - setupPC c) := by
    exact (setup_effect c s r.live).2.1
  have mem : memory (Wrapper.setup c s) = memory s := by
    unfold memory; rw [(setup_effect c s r.live).2.2.1]
  refine ⟨?_,⟨r.setup c,?_,?_,?_⟩,?_⟩
  · rw [pos,h.pc,BitVec.add_assoc,if_pos c.length_bound.1]
    cases c <;> rfl
  · rw [mem]; exact h.progress.saved
  · rw [mem]; exact h.progress.effect
  · rw [mem,Nat.add_zero]; exact h.progress.points

  · have regs := (setup_effect c s r.live).1
    constructor
    · rw [regs,Regs.get_set_same]; rfl
    · rw [regs,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_same,r.header,BitVec.add_comm,
        Crypto.X86_64.byteView_read64]
      exact payload

theorem Enter.linked (p : Entry l base fast auth a) (d : Headers l auth) (h : Enter l base a s c) :
    LinkedReplay (profileWrapperFamily fast base) auth s (setupLog c s) (Wrapper.setup c s) := by
  have u := h.progress.effect

  apply setup_linked _ h.pc h.progress.regs.live (p.image _ u) p.code
  rw [h.progress.regs.header]
  exact d c

theorem Enter.pair (p : Entry l base fast auth a) (q : Entry l base fast right b) (d : Headers l auth) (g : Headers l right)
    (h : Enter l base a s c) (j : Enter l base b t c) :
    ∃ e : List Event, e.length ≤ 5 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (Wrapper.setup c s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (Wrapper.setup c t) := by

  have eq : setupLog c s = setupLog c t := by
    unfold setupLog
    rw [h.pc,j.pc,h.progress.regs.header,j.progress.regs.header]
  refine ⟨_,?_,h.linked p d,by rw [eq];exact j.linked q g⟩
  cases c <;> simp [setupLog,Crypto.BlsXmd.X86_64.record,Wrapper.setupOps]

#print axioms Registers.setup
#print axioms Enter.setup
#print axioms Enter.linked
#print axioms Enter.pair

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
