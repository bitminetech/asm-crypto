import Proofs.KzgTrustedSetupOfBytes.RISCVStart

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

open Wrapper (arguments tested bumped)

structure Steady (s t : CPU) : Prop where
  lagrange : t.reg 9 = s.reg 9
  monomial : t.reg 18 = s.reg 18
  second : t.reg 19 = s.reg 19
  output : t.reg 20 = s.reg 20
  stack : t.reg 2#5 = s.reg 2#5
  data : t.reg 21 = s.reg 21
  dest : t.reg 23 = s.reg 23

  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5

  mem : t.mem = s.mem

structure Preserves (s t : CPU) : Prop extends Steady s t where
  counter : t.reg 22 = s.reg 22

theorem Registers.keep (r : Registers l a s) (h : Steady s t) : Registers l a t :=
  ⟨h.lagrange.trans r.lagrange,h.monomial.trans r.monomial,h.second.trans r.second,
    h.output.trans r.output,h.stack.trans r.sp,
    ⟨h.gp.trans r.fixed.gp,h.tp.trans r.fixed.tp⟩⟩

theorem Progress.keep (p : Progress l a s n) (h : Steady s t) : Progress l a t n := by
  refine ⟨p.regs.keep h,?_,?_,?_⟩
  all_goals unfold memory; rw [h.mem]
  · exact p.saved
  · exact p.effect
  · exact p.points

theorem Cursor.next (p : Cursor l s c n) (h : Steady s t) {j : Nat}
    (counter : t.reg 22 = BitVec.ofNat 64 j) : Cursor l t c j :=
  ⟨counter,h.data.trans p.data,fun ne => h.dest.trans (p.output ne)⟩

theorem Cursor.keep (p : Cursor l s c n) (h : Preserves s t) : Cursor l t c n :=
  p.next h.toSteady (h.counter.trans p.count)

theorem reverse_preserves (h : Wrapper.Stable s t) : Preserves s t := by
  constructor
  · constructor
    all_goals first | exact h.mem | apply h.keep <;> decide
  · apply h.keep <;> decide

theorem args_preserves (c : Series) (s : CPU) :
    Preserves s (arguments c s) := by
  constructor
  · constructor <;> simp (config := {decide := true}) [arguments,CPU.reg,CPU.put]
  · simp (config := {decide := true}) [arguments,CPU.reg,CPU.put]

theorem test_preserves (c : Series) (s : CPU) :
    Preserves s (tested c s) := by
  constructor
  · constructor <;> simp (config := {decide := true}) [tested,CPU.reg]
  · simp (config := {decide := true}) [tested,CPU.reg]

theorem bump_preserves (c : Series) (s : CPU) :
    Steady s (bumped c s) := by
  constructor <;> simp (config := {decide := true}) [bumped,CPU.reg,CPU.put]

#print axioms Registers.keep
#print axioms Progress.keep
#print axioms Cursor.next
#print axioms Cursor.keep
#print axioms reverse_preserves
#print axioms args_preserves
#print axioms test_preserves
#print axioms bump_preserves

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
