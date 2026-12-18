import Proofs.BlsHashToG2Point.ARMClearSetup
import Proofs.BlsClearCofactor.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.ClearCall

open Crypto.BlsClearCofactor.ARM64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view
  code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

open Crypto.BlsG1Double.ARM64 (ReturnFacts)

open Crypto.BlsG2MulNegX.ARM64 (Platform)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Mul.ARM64 (point_view read_view)

theorem full_abi {base : Word} {c : Invocation base} {t : Arm64.State}
    (facts : ReturnFacts c.cpu t) (kept : Platform c.cpu t) : ModeledCPUABI c.cpu t := by
  refine ⟨?_, facts.stack, kept.vectors, kept.fpsr, kept.threadPointer⟩
  funext i
  change t.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
    c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
  fin_cases i <;> first
    | exact facts.saved 0
    | exact facts.saved 1
    | exact facts.saved 2
    | exact facts.saved 3
    | exact facts.saved 4
    | exact facts.saved 5
    | exact facts.saved 6
    | exact facts.saved 7
    | exact facts.saved 8
    | exact facts.saved 9
    | exact facts.saved 10
    | exact facts.saved 11
    | apply kept.regs; decide


variable {l : Layout} {base : BitVec 64} {s t : Arm64.State}

structure Run (h : Setup l base s) (log : BlsClearCofactor.ARM64.Trace) (t : Arm64.State) : Prop where
  path : LinkedExecution base s log t
  abi : ModeledCPUABI s t
  pc : t.pc = s.readReg64 .lr
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running
  frame : ∀ p, ¬(scopeAt base s).exclusive p → t.mem.cells p = s.mem.cells p
  result : l.cleared s.mem t.mem

theorem restore (h : Setup l base s) {log : BlsClearCofactor.ARM64.Trace} {a : Arm64.State}
    (res : Complete (clipped (invoke h)) a log) : ∃ t, Run h log t := by
  have init : (clipped (invoke h)).cpu = view (scopeAt base s) s := rfl
  obtain ⟨t,path,eq,frame⟩ := restore_linked_path res.path s init
  have abi := full_abi (c := clipped (invoke h)) res.caller res.platform
  have pc := res.caller.returns
  have live := res.caller.live
  have status := res.status
  have value := res.value
  rw [eq] at abi pc live status
  rw [eq,init] at value
  refine ⟨t,path,⟨abi.nonvolatile,abi.stack,abi.vectors,abi.fpsr,abi.threadPointer⟩,
    pc,status,live,frame,?_⟩
  have out : Holds t.mem (s.readReg64 .x2)
      (BlsClearCofactor.reference (BlsG2Double.decode (readPoint s.mem (s.readReg64 .x0)))) := by
    simpa only [Holds,inputPoint,loc,BlsClearCofactor.locations,point_view,read_view,view_mem,view_reg] using value
  rw [h.dst,h.src] at out
  exact out

theorem pair (a : Setup l base s) (b : Setup l base t)
    (sp : s.sp = t.sp)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v e, e.length ≤ stepsBound ∧ Run a e u ∧ Run b e v := by
  obtain ⟨u,v,e,size,p,q⟩ := native_pair (clipped (invoke a)) (clipped (invoke b))
    ⟨sp,a.src.trans b.src.symm,a.temp.trans b.temp.symm,a.dst.trans b.dst.symm,lr⟩
  obtain ⟨x,r⟩ := restore a p
  obtain ⟨y,w⟩ := restore b q
  exact ⟨x,y,e,size,r,w⟩

#print axioms full_abi
#print axioms restore
#print axioms pair

end Crypto.BlsHashToG2Point.ARM64.ClearCall
