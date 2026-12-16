import Proofs.BlsG2MulNegX.RISCVResources

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5700000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.BlsG2Mul.Standard.RISCV64 (point_view read_view restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register restricted_read64 poly_restore_replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Neg (pointAt)
open Crypto.BlsG2Neg.RISCV64 (AmbientInvocation clipped ready_call callee_returned native_path
  native_result pointAt_restricted restore_child Executed)
variable {entry : CPU}

def mulRoute (c : BlsG2Mul.Standard.RISCV64.Resources (mulBase entry.pc)) (e : Trace) : Prop :=
  ∃ t, BlsG2Mul.Standard.RISCV64.CallRoute (BlsG2Mul.Standard.RISCV64.clip c) t e

theorem mul_path (c : BlsG2Mul.Standard.RISCV64.Resources (mulBase entry.pc)) :
    ∃ t e, Replay (linkedAt entry) c.cpu e t ∧ mulRoute (entry := entry) c e ∧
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
  refine ⟨out,e,embed_mul (entry := entry) c.pc raw,⟨small,route⟩,
    ⟨a.pc,a.sp,a.saved⟩,b,?_,frame⟩
  change Holds (view sc out).mem (BlsG2Mul.Standard.RISCV64.output d.cpu)
        (BlsG2Mul.reference (BlsG2Mul.Standard.RISCV64.inputScalar d.cpu) (BlsG2Mul.Standard.RISCV64.inputPoint d.cpu)) at value
  rw [initial] at value
  simpa only [Holds,BlsG2Mul.Standard.RISCV64.output,BlsG2Mul.Standard.RISCV64.inputPoint,
    BlsG2Mul.Standard.RISCV64.inputScalar,BlsG2Mul.Standard.RISCV64.point,BlsG2Mul.Standard.RISCV64.scalarPtr,
    readLimbs,view_mem,view_register,restricted_read64,read_view,point_view] using value

def negRoute (c : AmbientInvocation (negBase entry.pc)) (e : Trace) : Prop :=
  ∃ x y z, Executed (clipped c) x y z ∧ e = x ++ y ++ z

theorem neg_path (c : AmbientInvocation (negBase entry.pc)) :
    ∃ t e, Replay (linkedAt entry) c.cpu e t ∧ negRoute (entry := entry) c e ∧
      t.pc = c.cpu.reg 1 ∧ t.reg 2 = c.cpu.reg 2 ∧ t.reg 8 = c.cpu.reg 8 ∧ t.reg 10 = 0#64 ∧
      BlsG2Neg.EthLibResult (pointAt c.cpu.mem (BlsG2Neg.RISCV64.source c.cpu))
        (pointAt t.mem (BlsG2Neg.RISCV64.destination c.cpu)) ∧
      ∀ p, ¬(BlsG2Neg.RISCV64.scope (negBase entry.pc) c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p := by
  let d := clipped c
  let sc := BlsG2Neg.RISCV64.scope (negBase entry.pc) c.cpu
  have r := ready_call d
  have finished := callee_returned d r
  obtain ⟨x,y,z,path⟩ := native_path d r finished
  obtain ⟨u,a,uEq,f₁⟩ := poly_restore_replay (scope := sc) path.setup c.cpu rfl
  have atChild : u.pc = BlsG2Neg.RISCV64.calleeBase (negBase entry.pc) :=
    (congrArg CPU.pc uEq).symm.trans r.pc
  have pcSame := congrArg CPU.pc uEq
  obtain ⟨v,b,vEq,f₂⟩ := restore_child path.child u u uEq
    (fun i => fp_image_addr (b := u) (a := BlsG2Neg.RISCV64.called d.cpu) (show (BlsG2Neg.RISCV64.called d.cpu).pc = u.pc from pcSame) i)
  obtain ⟨t,j,tEq,f₃⟩ := poly_restore_replay (scope := sc) path.suffix v vEq
  have run := ((embed_neg (entry := entry) a).append (embed_fp (entry := entry) atChild b)).append (embed_neg (entry := entry) j)
  have result := native_result d r finished
  rw [tEq] at result
  refine ⟨t,_,run,⟨x,y,z,path,rfl⟩,result.returns,result.stack,result.saved 1,result.statusCode,?_,
    fun p away => (f₃ p away).trans ((f₂ p away).trans (f₁ p away))⟩
  simpa only [d,clipped,BlsG2Neg.RISCV64.source,BlsG2Neg.RISCV64.destination,view_mem,view_register,pointAt_restricted]
    using result.ethlib

#print axioms mul_path
#print axioms neg_path
end Crypto.BlsG2MulNegX.RISCV64
