import Proofs.BlsG1Mul.ARMStandardAddInvocation
set_option autoImplicit false
set_option maxRecDepth 12000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported

theorem work_same {s t : State} (stack : t.sp = s.sp) (memory : t.mem = s.mem) (work : Workspace s) :
    Workspace t := by
  have region : activeStack t = activeStack s := by unfold activeStack; rw [stack]
  exact ⟨region ▸ work.valid,fun p hit => memory ▸ work.read p (region ▸ hit),
    fun p hit => memory ▸ work.write p (region ▸ hit),
    by change ((t.sp &&& 15#64) == 0#64) = true; rw [stack]; exact work.aligned,
    stack ▸ work.pointAligned⟩

theorem double_code_same {base : Word} {s t : State} (stack : t.sp = s.sp) (memory : t.mem = s.mem)
    (code : DoubleCode base s) : DoubleCode base t := by
  have region : activeStack t = activeStack s := by unfold activeStack; rw [stack]
  exact ⟨fun image => memory ▸ code.loaded image,code.valid,code.poolValid,
    fun image => region ▸ code.away image,region ▸ code.poolAway,
    fun p hit => memory ▸ code.poolRead p hit,memory ▸ code.modulus,memory ▸ code.inverse⟩

theorem add_code_same {base : Word} {s t : State} (stack : t.sp = s.sp) (memory : t.mem = s.mem)
    (code : AddCode base s) : AddCode base t := by
  have region : activeStack t = activeStack s := by unfold activeStack; rw [stack]
  exact ⟨fun image => memory ▸ code.loaded image,code.valid,code.poolValid,code.oneValid,
    fun image => region ▸ code.away image,region ▸ code.poolAway,region ▸ code.oneAway,
    fun p hit => memory ▸ code.poolRead p hit,fun p hit => memory ▸ code.oneRead p hit,
    memory ▸ code.modulus,memory ▸ code.one,memory ▸ code.inverse⟩


#print axioms work_same
#print axioms double_code_same
#print axioms add_code_same
end Crypto.BlsG1Mul.ARM64.Standard
