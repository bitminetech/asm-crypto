import Proofs.KzgTrustedSetupOfBytes.ARMStart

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

open Wrapper (arguments tested bumped)

structure Steady (s t : State) : Prop where
  lagrange : t.readReg64 .x19 = s.readReg64 .x19
  monomial : t.readReg64 .x20 = s.readReg64 .x20
  second : t.readReg64 .x21 = s.readReg64 .x21
  output : t.readReg64 .x22 = s.readReg64 .x22
  stack : t.sp = s.sp
  data : t.readReg64 .x23 = s.readReg64 .x23
  dest : t.readReg64 .x25 = s.readReg64 .x25

  status : t.status = s.status
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  threadPointer : t.tpidrEl0 = s.tpidrEl0

  mem : t.mem = s.mem

structure Preserves (s t : State) : Prop extends Steady s t where
  counter : t.readReg64 .x24 = s.readReg64 .x24

theorem Registers.keep (r : Registers l fast a s) (h : Steady s t) : Registers l fast a t :=
  ⟨h.lagrange.trans r.lagrange,h.monomial.trans r.monomial,h.second.trans r.second,
    h.output.trans r.output,h.stack.trans r.sp,
    h.status.trans r.live,r.fixed.trans ⟨h.platform,BlsXmd.ARM64.vector_registers h.vectors,
      fun _ => h.vectors,h.fpsr,h.threadPointer⟩⟩

theorem Progress.keep (p : Progress l fast a s n) (h : Steady s t) : Progress l fast a t n := by
  refine ⟨p.regs.keep h,?_,?_,?_⟩
  all_goals unfold memory; rw [h.mem]
  · exact p.saved
  · exact p.effect
  · exact p.points

theorem Cursor.next (p : Cursor l s c n) (h : Steady s t) {j : Nat}
    (counter : t.readReg64 .x24 = BitVec.ofNat 64 j) : Cursor l t c j :=
  ⟨counter,h.data.trans p.data,fun ne => h.dest.trans (p.output ne)⟩

theorem Cursor.keep (p : Cursor l s c n) (h : Preserves s t) : Cursor l t c n :=
  p.next h.toSteady (h.counter.trans p.count)

theorem reverse_preserves (s : State) : Preserves s (Wrapper.reversedState s) := by
  constructor
  · constructor <;> rfl
  · rfl

theorem args_preserves (c : Series) (s : State) :
    Preserves s (arguments c s) := by
  constructor
  · constructor <;> rfl
  · rfl

theorem test_preserves (c : Series) (s : State) :
    Preserves s (tested c s) := by
  constructor
  · constructor <;> rfl
  · rfl

theorem bump_preserves (c : Series) (s : State) :
    Steady s (bumped c s) := by
  constructor <;> rfl

#print axioms Registers.keep
#print axioms Progress.keep
#print axioms Cursor.next
#print axioms Cursor.keep
#print axioms reverse_preserves
#print axioms args_preserves
#print axioms test_preserves
#print axioms bump_preserves

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
