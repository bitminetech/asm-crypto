import Proofs.KzgTrustedSetupOfBytes.X86Dispatch
import Proofs.KzgTrustedSetupOfBytes.Parsed
import Proofs.KzgTrustedSetupOfBytes.Walk
import Proofs.KzgTrustedSetupOfBytes.X86Close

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

attribute [local irreducible] start prepared

structure Registers (l : Layout v) (a s : Cpu) : Prop where
  lagrange : s.regs.get .rbx = l.lagrange.area.base
  monomial : s.regs.get .rbp = l.monomial.area.base
  second : s.regs.get .r12 = l.second.area.base
  output : s.regs.get .r13 = l.out
  sp : s.regs.get .rsp = (stack a).body
  live : s.ms = none

structure Progress (l : Layout v) (a s : Cpu) (n : Nat) : Prop where
  regs : Registers l a s
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  effect : Effect l.out (stack a) (memory a) (memory s)
  points : Prefix v l.out (memory s) n

structure Enter (l : Layout v) (base : Val) (a s : Cpu) (c : Series) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (setupPC c)
  progress : Progress l a s c.prior

structure Cursor (l : Layout v) (s : Cpu) (c : Series) (n : Nat) : Prop where
  count : s.regs.get .r15 = BitVec.ofNat 64 n
  data : s.regs.get .r14 = c.payload l

structure Loop (l : Layout v) (base : Val) (a s : Cpu) (c : Series) (n : Nat) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (if n < c.count then loopPC c else nextPC c)
  progress : Progress l a s (c.prior + n)
  cursor : Cursor l s c n

theorem Registers.header (h : Registers l a s) (c : Series) :
    Wrapper.header c s = (c.source l).area.base := by
  cases c
  · exact h.lagrange
  · exact h.monomial
  · exact h.second

theorem Progress.contents (p : Entry l base fast auth a) (h : Progress l a s n) :
    Contents l (memory s) := h.effect.inputs p.inputs p.data

theorem Progress.update (p : Entry l base fast auth a) (h : Progress l a s (c.prior + i.val))
    (r : Registers l a t)
    (eff : ItemEffect (c := c) l (stack a) i (memory s) (memory t))
    (written : Written v l.out (memory t) (c.position i)) :
    Progress l a t (c.prior + (i.val+1)) := by
  rw [← Nat.add_assoc]
  exact ⟨r,h.saved.trans eff.saved,h.effect.trans (eff.effect p.inputs.valid),
    eff.advance p.inputs h.points written⟩

theorem Loop.next (h : Loop l base a s c c.count) :
    s.rip = base + BitVec.ofNat 64 (nextPC c) := by
  rw [h.pc,if_neg (Nat.lt_irrefl _)]

theorem Loop.monomial (h : Loop l base a s .lagrange 4096) :
    Enter l base a s .monomial := ⟨h.next,h.progress⟩

theorem Loop.second (h : Loop l base a s .monomial 4096) :
    Enter l base a s .second := ⟨h.next,h.progress⟩

theorem Loop.finish (sz : Sized v) (h : Loop l base a s .second 65) :
    Ready l base .accepted a s :=
  ⟨h.next,h.progress.regs.sp,h.progress.saved,
    Answer.success h.progress.effect sz h.progress.points,h.progress.regs.live⟩

theorem Entry.initial (p : Entry l base fast auth a) (sz : Sized v) :
    Enter l base a (screen v a) .lagrange := by
  have z := fixed v a
  have mem : (screen v a).mem = (start a).mem := by
    rw [z.mem]
    unfold prepared
    rfl
  have stk : (screen v a).regs.get .rsp = (stack a).body := by
    rw [z.stack]
    unfold prepared
    exact p.capture.stack
  refine ⟨?_,⟨⟨z.lagrange.trans p.lagrange,z.monomial.trans p.monomial,
    z.second.trans p.second,z.output.trans p.output,stk,?_⟩,?_,
    p.screen_frame.effect _,Prefix.initial _ _ _⟩⟩
  · rw [p.screen_pc,if_pos sz]; rfl
  · rw [z.live]
    unfold prepared
    exact p.capture.live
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

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
