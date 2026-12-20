import Proofs.KzgVerifyKzgProof.RISCVArrange

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Launched (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (delta c)
  sp : s.reg 2#5 = (stack a).child
  link : s.reg 1#5 = base + BitVec.ofNat 64 (returnPC c)
  actual : parameters l c s
  step : Progress l v a s
  ready : Ready l v (memory s) c
  settings : s.reg 9 = l.settings
  commitment : s.reg 18 = l.commitment
  z : s.reg 19 = l.z
  y : s.reg 20 = l.y
  proof : s.reg 21 = l.proof
  valid : s.reg 23 = l.valid
  area : s.reg 24 = l.worker.area

theorem AtCall.launch (h : AtCall l v base a s c) :
    Launched l v base a (entered c base s) c := by
  have sp : s.reg 2#5 = (stack a).child := by
    rw [h.regs.sp,Stack.child,show (stack a).link = 0 by rfl]
    simp
  obtain ⟨_,⟨_,settings,cm,z,y,proof,valid,work⟩,⟨room,trail,saved,⟨gp,tp⟩⟩,ready,actual⟩ := h
  refine ⟨rfl,?_,?_,?_,⟨room,trail,saved,⟨?_,?_⟩⟩,ready,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_3 =>
    cases c <;> simpa (config := {decide := true}) [parameters,entered,CPU.reg,CPU.put] using actual
  all_goals simp (config := {decide := true}) [entered,CPU.reg,CPU.put] at sp settings cm z y proof valid work gp tp ⊢
  all_goals assumption

#print axioms AtCall.launch

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
