import Proofs.KzgTrustedSetupOfBytes.X86Start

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

open Wrapper (arguments tested bumped)

structure Steady (s t : Cpu) : Prop where
  lagrange : t.regs.get .rbx = s.regs.get .rbx
  monomial : t.regs.get .rbp = s.regs.get .rbp
  second : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .r13 = s.regs.get .r13
  stack : t.regs.get .rsp = s.regs.get .rsp
  data : t.regs.get .r14 = s.regs.get .r14

  live : t.ms = none

  mem : t.mem = s.mem

structure Preserves (s t : Cpu) : Prop extends Steady s t where
  counter : t.regs.get .r15 = s.regs.get .r15

theorem Registers.keep (r : Registers l a s) (h : Steady s t) : Registers l a t :=
  ⟨h.lagrange.trans r.lagrange,h.monomial.trans r.monomial,h.second.trans r.second,
    h.output.trans r.output,h.stack.trans r.sp,h.live⟩

theorem Progress.keep (p : Progress l a s n) (h : Steady s t) : Progress l a t n := by
  refine ⟨p.regs.keep h,?_,?_,?_⟩
  all_goals unfold memory; rw [h.mem]
  · exact p.saved
  · exact p.effect
  · exact p.points

theorem Cursor.next (p : Cursor l s c n) (h : Steady s t) {j : Nat}
    (counter : t.regs.get .r15 = BitVec.ofNat 64 j) : Cursor l t c j :=
  ⟨counter,h.data.trans p.data⟩

theorem Cursor.keep (p : Cursor l s c n) (h : Preserves s t) : Cursor l t c n :=
  p.next h.toSteady (h.counter.trans p.count)

theorem reverse_preserves (h : Wrapper.Stable s t) : Preserves s t := by
  constructor
  · constructor
    all_goals first | exact h.mem | exact h.live | apply h.keep <;> decide
  · apply h.keep <;> decide

theorem args_preserves (c : Series) (s : Cpu) (live : s.ms = none) :
    Preserves s (arguments c s) := by

  obtain ⟨_,_,_,mem,a,keep⟩ := Wrapper.args_effect c s live
  constructor
  · constructor
    all_goals first | exact mem | exact a | apply keep <;> decide
  · apply keep <;> decide

theorem test_preserves (c : Series) (s : Cpu) (live : s.ms = none) :
    Preserves s (tested c s) := by
  constructor
  · constructor <;> first | exact live | rfl
  · first | exact live | rfl

theorem bump_preserves (c : Series) (s : Cpu) (live : s.ms = none) :
    Steady s (bumped c s) := by

  constructor
  all_goals simp (config := {decide := true}) [bumped,Regs.get_set_ne,live]

#print axioms Registers.keep
#print axioms Progress.keep
#print axioms Cursor.next
#print axioms Cursor.keep
#print axioms reverse_preserves
#print axioms args_preserves
#print axioms test_preserves
#print axioms bump_preserves

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
