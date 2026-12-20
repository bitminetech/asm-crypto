import Proofs.KzgVerifyBlobKzgProof.RISCVArrange

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


structure Launched (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (delta c)
  sp : s.reg 2#5 = (stack a).child
  link : s.reg 1#5 = base + BitVec.ofNat 64 (returnPC c)
  actual : parameters l base c s
  step : Progress l v a s
  ready : Ready l v (memory s) c
  settings : s.reg 9 = l.settings
  blob : s.reg 18 = l.blob
  commitment : s.reg 19 = l.commitment
  proof : s.reg 20 = l.proof
  valid : s.reg 22 = l.valid
  area : s.reg 24 = l.worker.area
  poly : s.reg 23 = l.poly.base

theorem AtCall.launch (h : AtCall l v base a s c) :
    Launched l v base a (entered c base s) c := by
  have sp : s.reg 2#5 = (stack a).child := by
    rw [h.regs.sp,Stack.child,show (stack a).link = 0 by rfl]
    simp
  obtain ⟨_,⟨_,settings,blob,cm,proof,valid,⟨work,poly⟩⟩,⟨room,trail,saved,⟨gp,tp⟩⟩,ready,actual⟩ := h
  refine ⟨rfl,?_,?_,?_,⟨room,trail,saved,⟨?_,?_⟩⟩,ready,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_3 =>
    cases c <;> simpa (config := {decide := true}) [parameters,entered,CPU.reg,CPU.put] using actual
  all_goals simp (config := {decide := true}) [entered,CPU.reg,CPU.put] at sp settings blob cm proof valid work poly gp tp ⊢
  all_goals assumption

#print axioms AtCall.launch

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
