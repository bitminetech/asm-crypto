import Proofs.BlsG2Compress.RISCVNative

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

abbrev Allowed (authority : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess authority (memoryEvent a)

private theorem Allowed.append {authority : BorrowScope} {a b : List (List Access)}
    (first : Allowed authority a) (last : Allowed authority b) : Allowed authority (a ++ b) := by
  intro e found access ha
  exact (List.mem_append.mp found).elim (fun h => first e h access ha) (fun h => last e h access ha)

private theorem BytesNative.allowed {base : Addr} {c : Invocation base}
    {child : Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation (Callee.toHigh.base base)}
    {entry p q r s out : CPU} {a b d e f : List (List Access)}
    (path : BytesNative child entry a b d e f p q r s out) (ctx : Context c entry) :
    Allowed (scope base c.cpu) (Crypto.BlsFpToBytes.RISCV64.StandardCall.events a b d e f) :=
  let cp := ctx.advancePoly path.start
  let cq := cp.advancePoly path.before
  let cr := cq.advancePoly path.product
  let cs := cr.advancePoly path.after
  (Allowed.append (path.start.borrowed_accesses ctx.authority) (path.before.borrowed_accesses cp.authority)).append
    (path.product.borrowed_accesses cq.authority) |>.append (path.after.borrowed_accesses cr.authority) |>.append
      (path.finish.borrowed_accesses cs.authority)

theorem Native.borrowed {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (path : Native c s events t) : Allowed (scope base c.cpu) events := by
  induction path with
  | wrapper ctx replay => exact replay.borrowed_accesses ctx.authority
  | affine path =>
    have accesses := path.borrowed
    rw [affineInvocation_scope] at accesses
    exact accesses
  | bytes ctx path => exact path.allowed ctx
  | sign ctx path => exact path.allowed ctx.authority
  | append _ _ before after => exact Allowed.append before after

inductive Scheduled {base : Addr} {c : Invocation base} (env : c.Environment) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | wrapper {tick m s events final t} (walk : SailRun env.schedule tick m s events final t) :
      Scheduled env tick m s events final t
  | affine {tick m s events final t}
      (walk : Crypto.BlsG2Affine.RISCV64.SailPath env.schedule (inverseAddress base) tick m s events final t) :
      Scheduled env tick m s events final t
  | polynomial {tick m s events final t} (walk : PolySailRun env.schedule tick m s events final t) :
      Scheduled env tick m s events final t
  | append {tick m mid final s t u a b} (first : Scheduled env tick m s a mid t)
      (last : Scheduled env (tick+a.length) mid t b final u) : Scheduled env tick m s (a ++ b) final u

set_option maxRecDepth 21000 in
set_option maxHeartbeats 6800000 in
theorem Native.realize {base : Addr} {c : Invocation base} {s t actual : CPU} {events}
    (path : Native c s events t) (env : c.Environment) (tick : Nat) {m : Machine}
    (related : BorrowAgreement (scope base c.cpu).protected s actual) (board : ScalarBoard m)
    (start : StateAgrees m actual) :
    ∃ final out, Scheduled env tick m actual events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement (scope base c.cpu).protected t out := by
  induction path generalizing tick m actual with
  | wrapper ctx path =>
    obtain ⟨final,out,run,state,sys,agreement⟩ := wrapper_retire path ctx env tick related board start
    exact ⟨final,out,.wrapper run,state,sys,agreement⟩
  | affine path =>
    obtain ⟨final,out,run,state,sys,agreement⟩ := affine_retire c path env tick related board start
    exact ⟨final,out,.affine run,state,sys,agreement⟩
  | bytes ctx path =>
    obtain ⟨final,out,run,state,sys,agreement⟩ := path.retire ctx env tick related board start
    exact ⟨final,out,.polynomial run,state,sys,agreement⟩
  | sign ctx path =>
    obtain ⟨final,out,run,state,sys,agreement⟩ := SignRun.retire path ctx env tick related board start
    exact ⟨final,out,.polynomial run,state,sys,agreement⟩
  | @append s t u a b _ _ first last =>
    obtain ⟨mid,out,p,state,sys,agreement⟩ := first tick related board start
    obtain ⟨final,result,q,lastState,lastSys,lastAgreement⟩ :=
      last (tick+a.length) agreement (board.of_system sys) state
    exact ⟨final,result,.append p q,lastState,sys.trans lastSys,lastAgreement⟩

def SailExecution {base : Addr} {c : Invocation base} (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ m, Scheduled env 0 env.machine c.cpu events m out ∧ StateAgrees m out ∧ SystemRegistersAgree env.machine m

private theorem transport {base : Addr} (c : Invocation base) {s t : CPU} (result : Result c s)
    (same : BorrowAgreement (scope base c.cpu).protected s t) : Result c t := by
  have reg (r : Reg) : t.reg r = s.reg r := by simp only [CPU.reg,same.registers]
  have bytes : outputBytes t.mem (output c.cpu).base = outputBytes s.mem (output c.cpu).base := by
    apply Vector.ext
    intro index fits
    simp only [outputBytes,Vector.getElem_ofFn]
    have inside := caller_region_contains_offset (output c.cpu) c.outputWindow.extent index fits
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (same.memory _ (.inr (.inl inside))).symm)
  exact ⟨bytes.trans result.bytes,(reg _).trans result.status,same.pc.symm.trans result.pc,
    (reg _).trans result.stack,fun i => (reg _).trans (result.saved i),fun r h => (reg _).trans (result.fixed r h),
    fun p held away => (same.memory p held).symm.trans (result.frame p held away)⟩

theorem realize {base : Addr} (c : Invocation base) (env : c.Environment) {out : CPU} {events}
    (run : Native c c.cpu events out) (result : Result c out) :
    ∃ actual, SailExecution env events actual ∧ Result c actual := by
  obtain ⟨m,final,walk,state,sys,agreement⟩ := run.realize env 0 (BorrowAgreement.refl _ _) env.board env.initial
  exact ⟨final,⟨m,walk,state,sys⟩,transport c result agreement⟩

end Crypto.BlsG2Compress.RISCV64
