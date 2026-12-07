import Proofs.BlsPsi.RISCVAffineAdmission
import Proofs.BlsPsi.RISCVWrapperSail

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

private theorem masked_pc {s t : CPU} (pc : s.pc = t.pc) : (maskedCPU s).pc = (maskedCPU t).pc :=
  (masked_entry s).pc.trans ((congrArg (· + 64#64) pc).trans (masked_entry t).pc.symm)

theorem affine_setup_same {s t : CPU} (same : SamePublic s t) : affineTrace s = affineTrace t := by
  have args : observations (Child.affine.args ++ [Child.affine.call]) (maskedCPU s) =
      observations (Child.affine.args ++ [Child.affine.call]) (maskedCPU t) :=
    sized_phase_public (by decide +kernel : sizedPhaseChecked 400 [] [] (Child.affine.args ++ [Child.affine.call]) = true)
      (by decide +kernel) (masked_pc same.1) (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [affineTrace,affineTrace,headMaskTrace,headMaskTrace,scan_same same,same.1,args]

def affineCall {base : Addr} (c : Invocation base) := affine_invocation (affine_entry c)

theorem affine_public {base : Addr} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    Crypto.BlsG2Affine.RISCV64.Public (affineCall c).cpu (affineCall d).cpu := by
  let e := affine_entry c
  let f := affine_entry d
  obtain ⟨_,stack,point,_⟩ := same
  refine ⟨e.input.trans (point.trans f.input.symm),?_,?_,e.link.trans f.link.symm⟩
  · have a : (affineScratch c.cpu).base = (affineScratch d.cpu).base := by
      rw [affine_scratch_shape,affine_scratch_shape]; exact congrArg (· - 400#64) stack
    exact e.output.trans (a.trans f.output.symm)
  · exact e.stack.trans ((congrArg (· - 400#64) stack).trans f.stack.symm)

theorem affine_pair {base : Addr} (c d : Invocation base) (same : SamePublic c.cpu d.cpu) :
    ∃ s t trace, trace.length ≤ Crypto.BlsG2Affine.RISCV64.instructionBound ∧
      Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) trace s ∧
      Crypto.BlsG2Affine.RISCV64.Native (affineCall d) (affineCPU d.cpu) trace t ∧
      Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s ∧
      Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall d) t :=
  Crypto.BlsG2Affine.RISCV64.paired (affineCall c) (affineCall d) (affine_public c d same)

theorem retire_affine {base : Addr} {c : Invocation base} {s initial : CPU} {events : List (List Access)}
    (path : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) events s)
    (env : MemorySchedule (scope base c.cpu).protected) (tick : Nat)
    (agree : BorrowAgreement (scope base c.cpu).protected c.cpu initial)
    (ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m initial) :
    ∃ middle out prefixCPU final,
      SailRun env tick m initial (affineTrace c.cpu) middle prefixCPU ∧
      Crypto.BlsG2Affine.RISCV64.SailPath env (affineInverseBase base c.cpu)
        (tick+(affineTrace c.cpu).length) middle prefixCPU events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree m final ∧
      BorrowAgreement (scope base c.cpu).protected s out := by
  obtain ⟨mid,prefixCPU,first,ctx,safe,rel⟩ := wrapper_retire (through_affine_setup c)
    (Context.initial c) env tick agree ram board state
  obtain ⟨last,out,replay,view,kept,relation⟩ := path.scheduled env ram
    (tick+(affineTrace c.cpu).length) (board.of_system safe) ctx rel
  have address := affine_base_agrees (affine_entry c)
  rw [show Crypto.BlsG2Affine.RISCV64.inverseBase (affineCall c).cpu = _ from address] at replay
  exact ⟨mid,out,prefixCPU,last,first,replay,view,safe.trans kept,relation⟩

end Crypto.BlsPsi.RISCV64
