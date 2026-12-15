import Proofs.BlsFinalExponentiation.ARMDispatch

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12CyclotomicPow.ARM64 (PlatformFrame)
open Crypto.HMACSHA256 (stackRegion regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Mul (values whole)
open Arm64 (State)

def childBudget : Op → Nat
  | .inverse => BlsFp12Inverse.ARM64.instructionBound
  | .conjugate => BlsFp12Conjugate.ARM64.stepBound
  | .multiply _ => BlsFp12MulStandard.ARM64.instructionBound
  | .frobenius => BlsFp12Frobenius.ARM64.stepsBound
  | .power _ => BlsFp12CyclotomicPow.ARM64.stepBound

def machine (base : Word) : Machine State InstructionObservation where
  memory := State.mem
  run := LinkedExecution base
  append := fun first last => first.append last
  cost st := (arguments st.site).length + 1 + childBudget st.site.op

structure Returned (l : Layout) (site : Site) (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  status : t.readReg64 .x0 = 0#64
  pointers : Pointers l t
  platform : PlatformFrame s t
  effect : Effect l site s.mem t.mem

def Paired (base : Word) (l : Layout) (site : Site) (s t : State) : Prop :=
  ∃ u v events, events.length ≤ childBudget site.op ∧
    LinkedExecution base s events u ∧ LinkedExecution base t events v ∧
    Returned l site s u ∧ Returned l site t v

structure AtCall (base : Word) (l : Layout) (st : Stage) (s : State) : Prop extends Located base l st s where
  depth : l.child = stackRegion s.sp 3664
  valid : l.child.Valid

theorem AtCall.inside {base : Word} {l : Layout} {st : Stage} {s : State}
    (h : AtCall base l st s) (n : Nat) (bound : n ≤ 3664) (p : Word)
    (hit : (stackRegion s.sp n).Contains p) : l.child.Contains p := by
  apply regionSlice_inside _ (3664 - n) n h.valid
  · rw [h.depth]
    change 3664 - n + n ≤ 3664
    omega
  · rw [h.depth, stackRegion_slice _ _ _ _ (by omega), Nat.sub_sub_self bound]
    exact hit

theorem Pointers.abi {l : Layout} {s t : State} (h : Pointers l s)
    (abi : ModeledCPUABI s t) : Pointers l t :=
  ⟨(congrFun abi.nonvolatile (1 : Fin 13)).trans h.dst,
   (congrFun abi.nonvolatile (2 : Fin 13)).trans h.src,
   (congrFun abi.nonvolatile (3 : Fin 13)).trans h.work,
   (congrFun abi.nonvolatile (4 : Fin 13)).trans h.table⟩

theorem Pointers.saved {l : Layout} {s t : State} (h : Pointers l s)
    (restored : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    Pointers l t :=
  ⟨(restored 2).trans h.dst, (restored 3).trans h.src,
   (restored 4).trans h.work, (restored 5).trans h.table⟩

theorem abi_platform {s t : State} (abi : ModeledCPUABI s t) : PlatformFrame s t :=
  ⟨congrFun abi.nonvolatile 0, abi.vectors, abi.fpsr, abi.threadPointer⟩

end Crypto.BlsFinalExponentiation.ARM64
