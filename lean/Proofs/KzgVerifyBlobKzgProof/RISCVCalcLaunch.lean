import Proofs.KzgVerifyBlobKzgProof.RISCVCalcPrepare

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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


open Wrapper.Follow
variable {c : Calculation}

structure AtCalc (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Calculation) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callPC c)
  regs : Registers l (stack a) s false
  step : Progress l v a s
  cm : Commitment l v (memory s)
  polynomial : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)
  header : (memory s).read64 l.temp.base = requiredHeader c
  actual : calcParameters l c s

theorem Calculate.atCalc (p : Entry l v base a) (h : Calculate l v base a s c) :
    AtCalc l v base a (arranged c s) c := by
  have w : Workspace l v := ⟨p.inputs.valid,h.step.room⟩
  have note := h.header p
  obtain ⟨trail,save⟩ := note.step p.inputs w
  have kept : BlsXmd.RISCV64.Plain a (arranged c s) := by
    have gp := h.step.fixed.gp
    have tp := h.step.fixed.tp
    cases c <;> constructor
    all_goals simp (config := {decide := true}) [arranged,CPU.reg,CPU.put,CPU.advance,CPU.write] at gp tp ⊢
    all_goals assumption
  exact ⟨h.at_call,h.registers,⟨h.step.room,h.step.trail.trans trail,h.step.saved.trans save,kept⟩,
    note.commitment w h.cm,note.poly w h.poly,fun eq => note.z w (h.z eq),note.value,h.actual⟩

structure CalcLaunch (l : Layout) (v : Input) (base : Address) (a s : CPU) (c : Calculation) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (delta c)
  sp : s.reg 2#5 = (stack a).child
  link : s.reg 1#5 = base + BitVec.ofNat 64 (returnPC c)
  actual : calcParameters l c s
  step : Progress l v a s
  cm : Commitment l v (memory s)
  polynomial : PolynomialAt l v (memory s)
  z : c = .evaluate → Z l v (memory s)
  header : (memory s).read64 l.temp.base = requiredHeader c
  settings : s.reg 9 = l.settings
  blob : s.reg 18 = l.blob
  commitment : s.reg 19 = l.commitment
  proof : s.reg 20 = l.proof
  valid : s.reg 22 = l.valid
  area : s.reg 24 = l.worker.area
  poly : s.reg 23 = l.poly.base

theorem AtCalc.launch (h : AtCalc l v base a s c) :
    CalcLaunch l v base a (entered c base s) c := by
  have sp : s.reg 2#5 = (stack a).child := by
    rw [h.regs.sp,Stack.child,show (stack a).link = 0 by rfl]
    simp
  obtain ⟨_,⟨_,settings,blob,cm,proof,valid,⟨work,poly⟩⟩,⟨room,trail,saved,⟨gp,tp⟩⟩,point,polynomial,z,cap,actual⟩ := h
  refine ⟨rfl,?_,?_,?_,⟨room,trail,saved,⟨?_,?_⟩⟩,point,polynomial,z,cap,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_3 =>
    cases c <;> simpa (config := {decide := true}) [calcParameters,entered,CPU.reg,CPU.put] using actual
  all_goals simp (config := {decide := true}) [entered,CPU.reg,CPU.put] at sp settings blob cm proof valid work poly gp tp ⊢
  all_goals assumption

#print axioms Calculate.atCalc
#print axioms AtCalc.launch

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
