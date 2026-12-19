import Proofs.BlsG2Mul.RISCVStandardOriginal
import Proofs.BlsG2Mul.RISCVStandardPlatform
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5700000
namespace Crypto.BlsSign.RISCV64.Multiplier
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.BlsG2Mul.Standard.RISCV64 (point_view read_view restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register restricted_read64)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsG2Mul (Holds)

abbrev Trace := List (List Access)
variable {base : Addr}
def mulRoute (c : BlsG2Mul.Standard.RISCV64.Resources base) (e : Trace) : Prop :=
  ∃ t, BlsG2Mul.Standard.RISCV64.CallRoute (BlsG2Mul.Standard.RISCV64.clip c) t e

theorem mul_path (c : BlsG2Mul.Standard.RISCV64.Resources base) :
    ∃ t e, Replay (BlsG2Mul.Standard.RISCV64.linkedAt c.cpu) c.cpu e t ∧ mulRoute c e ∧
      ReturnFacts c.cpu t ∧ t.reg 10#5 = 0#64 ∧
      Holds t.mem (BlsG2Mul.Standard.RISCV64.output c.cpu)
        (BlsG2Mul.reference (BlsG2Mul.Standard.RISCV64.inputScalar c.cpu) (BlsG2Mul.Standard.RISCV64.inputPoint c.cpu)) ∧
      ∀ p, ¬(BlsG2Mul.Standard.RISCV64.scopeAt c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p := by
  let sc := BlsG2Mul.Standard.RISCV64.scopeAt c.cpu
  let d := BlsG2Mul.Standard.RISCV64.clip c
  obtain ⟨small,e,path,route,result⟩ := BlsG2Mul.Standard.RISCV64.native_call d
  have initial : d.cpu = view sc c.cpu := rfl
  obtain ⟨out,raw,eq,frame⟩ := restore_replay (scope := sc) path c.cpu initial
  rw [initial,BlsG2Mul.Standard.RISCV64.linked_at_view] at raw
  have a := result.caller
  have b := result.status
  have value := result.value
  change ReturnFacts d.cpu small at a
  rw [eq] at a b value
  refine ⟨out,e,raw,⟨small,route⟩,
    ⟨a.pc,a.sp,a.saved⟩,b,?_,frame⟩
  change Holds (view sc out).mem (BlsG2Mul.Standard.RISCV64.output d.cpu)
        (BlsG2Mul.reference (BlsG2Mul.Standard.RISCV64.inputScalar d.cpu) (BlsG2Mul.Standard.RISCV64.inputPoint d.cpu)) at value
  rw [initial] at value
  simpa only [Holds,BlsG2Mul.Standard.RISCV64.output,BlsG2Mul.Standard.RISCV64.inputPoint,
    BlsG2Mul.Standard.RISCV64.inputScalar,BlsG2Mul.Standard.RISCV64.point,BlsG2Mul.Standard.RISCV64.scalarPtr,
    readLimbs,view_mem,view_register,restricted_read64,read_view,point_view] using value


open Crypto.BlsG2Mul.Standard.RISCV64
variable {c d : Resources base} {e f : Trace}

theorem mul_count (h : mulRoute c e) : e.length = stepsBound := by
  obtain ⟨_,route⟩ := h
  exact call_count route

theorem mul_public (h : mulRoute c e) (j : mulRoute d f) (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨_,x⟩ := h
  obtain ⟨_,y⟩ := j
  exact call_events x y ⟨same.pc,same.stack,same.src,same.key,same.dst,same.link⟩

#print axioms mul_path
#print axioms mul_count
#print axioms mul_public

end Crypto.BlsSign.RISCV64.Multiplier
