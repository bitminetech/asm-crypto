import Proofs.KzgTrustedSetupOfBytes.ARMDispatch
import Proofs.KzgTrustedSetupOfBytes.Parsed
import Proofs.KzgTrustedSetupOfBytes.Walk
import Proofs.KzgTrustedSetupOfBytes.ARMClose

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

attribute [local irreducible] start prepared

structure Registers (l : Layout v) (fast : Bool) (a s : State) : Prop where
  lagrange : s.readReg64 .x19 = l.lagrange.area.base
  monomial : s.readReg64 .x20 = l.monomial.area.base
  second : s.readReg64 .x21 = l.second.area.base
  output : s.readReg64 .x22 = l.out
  sp : s.sp = (stack a).body
  live : s.status = .Running
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a s

structure Progress (l : Layout v) (fast : Bool) (a s : State) (n : Nat) : Prop where
  regs : Registers l fast a s
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  effect : Effect l.out (stack a) (memory a) (memory s)
  points : Prefix v l.out (memory s) n

structure Enter (l : Layout v) (base : Address) (fast : Bool) (a s : State) (c : Series) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (setupPC c)
  progress : Progress l fast a s c.prior

structure Cursor (l : Layout v) (s : State) (c : Series) (n : Nat) : Prop where
  count : s.readReg64 .x24 = BitVec.ofNat 64 n
  data : s.readReg64 .x23 = c.payload l
  output : c ≠ .lagrange → s.readReg64 .x25 = l.out + BitVec.ofNat 64 c.bias

structure Loop (l : Layout v) (base : Address) (fast : Bool) (a s : State) (c : Series) (n : Nat) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (if n < c.count then loopPC c else nextPC c)
  progress : Progress l fast a s (c.prior + n)
  cursor : Cursor l s c n

theorem Registers.header (h : Registers l fast a s) (c : Series) :
    Wrapper.header c s = (c.source l).area.base := by
  cases c
  · exact h.lagrange
  · exact h.monomial
  · exact h.second

theorem Progress.contents (p : Entry l base a) (h : Progress l fast a s n) :
    Contents l (memory s) := h.effect.inputs p.inputs p.data

theorem Progress.update (p : Entry l base a) (h : Progress l fast a s (c.prior + i.val))
    (r : Registers l fast a t)
    (eff : ItemEffect (c := c) l (stack a) i (memory s) (memory t))
    (written : Written v l.out (memory t) (c.position i)) :
    Progress l fast a t (c.prior + (i.val+1)) := by
  rw [← Nat.add_assoc]
  exact ⟨r,h.saved.trans eff.saved,h.effect.trans (eff.effect p.inputs.valid),
    eff.advance p.inputs h.points written⟩

theorem Loop.next (h : Loop l base fast a s c c.count) :
    s.pc = base + BitVec.ofNat 64 (nextPC c) := by
  rw [h.pc,if_neg (Nat.lt_irrefl _)]

theorem Loop.monomial (h : Loop l base fast a s .lagrange 4096) :
    Enter l base fast a s .monomial := ⟨h.next,h.progress⟩

theorem Loop.second (h : Loop l base fast a s .monomial 4096) :
    Enter l base fast a s .second := ⟨h.next,h.progress⟩

theorem Loop.finish (sz : Sized v) (h : Loop l base fast a s .second 65) :
    Ready l base fast .accepted a s :=
  ⟨h.next,h.progress.regs.sp,h.progress.saved,
    Answer.success h.progress.effect sz h.progress.points,h.progress.regs.live,h.progress.regs.fixed⟩

theorem Entry.initial (p : Entry l base a) (sz : Sized v) :
    Enter l base fast a (screen v a) .lagrange := by
  have z := fixed v a
  have mem : (screen v a).mem = (start a).mem := by
    rw [z.mem]
    unfold prepared
    rfl
  have stk : (screen v a).sp = (stack a).body := by
    rw [z.stack]
    unfold prepared
    exact p.capture.stack
  refine ⟨?_,⟨⟨z.lagrange.trans p.lagrange,z.monomial.trans p.monomial,
    z.second.trans p.second,z.output.trans p.output,stk,?_,?_⟩,?_,
    p.screen_frame.effect _,Prefix.initial _ _ _⟩⟩
  · rw [p.screen_pc,if_pos sz]; rfl
  · rw [z.status]
    unfold prepared
    exact p.capture.live.trans p.regs.live
  · have vec : (screen v a).vregs = a.vregs := by
      rw [z.vectors]
      unfold prepared
      exact p.capture.vectors
    refine ⟨?_,BlsXmd.ARM64.vector_registers vec,fun _ => vec,?_,?_⟩
    · rw [z.platform]; unfold prepared; exact p.capture.platform
    · rw [z.fpsr]; unfold prepared; exact p.capture.fpsr
    · rw [z.threadPointer]; unfold prepared; exact p.capture.threadPointer
  · unfold memory
    rw [mem]
    exact fun _ _ => rfl

#print axioms Registers.header
#print axioms Progress.contents
#print axioms Progress.update
#print axioms Loop.next
#print axioms Loop.monomial
#print axioms Loop.second
#print axioms Loop.finish
#print axioms Entry.initial

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
