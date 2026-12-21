import Proofs.KzgRecoverCellsAndKzgProofs.ARMFourierRun
import Proofs.KzgCosetFft.ARMEqual
import Proofs.KzgComputeCells.ARMFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Cosets
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.CosetFft.ARM64
open Crypto.Kzg.ComputeCells.ARM64 (Holds Unwritten linked_keeps)
open Crypto.Kzg.Domain.Qualified.ARM64 (operation_frame)

variable {base p : Address} {s u t : State} {tick : Nat} {es : Trace}
  {a b : Call base}

private theorem keepFrPow {I : Type} {img : I → Arm64.Program}
    {env : Environment base u} {m n : Crypto.ARM64.CallFrame.State}
    (run : FrPow.ARM64.FramedSchedule img env FrPow.ARM64.modelStep (FrPow.ARM64.modelEnvironment env)
      tick m es n)
    (h : Holds env p) (off : Unwritten p es) :
    n.cpu.mem.cells p = m.cpu.mem.cells p := by
  induction run with
  | nil => rfl
  | @cons tick before after out op routine tail allow _ _ _ _ _ model _ _ ih =>
    have eq := ih (fun e hit => off e (List.mem_cons_of_mem _ hit))
    rw [model] at eq
    exact eq.trans ((operation_frame allow (env.advance tick before.cpu) p
      (off _ List.mem_cons_self)).trans (h tick before.cpu))

private theorem keepFft {img : Fft.ARM64.Part → Arm64.Program}
    {env : Environment base u} {m n : Crypto.ARM64.CallFrame.State}
    (run : Fft.ARM64.FramedSchedule img env Fft.ARM64.modelStep (Fft.ARM64.modelEnvironment env)
      tick m es n)
    (h : Holds env p) (off : Unwritten p es) :
    n.cpu.mem.cells p = m.cpu.mem.cells p := by
  induction run with
  | nil => rfl
  | @cons tick before after out op routine tail allow _ _ _ _ _ model _ _ ih =>
    have eq := ih (fun e hit => off e (List.mem_cons_of_mem _ hit))
    rw [model] at eq
    exact eq.trans ((operation_frame allow (env.advance tick before.cpu) p
      (off _ List.mem_cons_self)).trans (h tick before.cpu))

theorem outer {env : Environment base u}
    (run : Wrap env tick s es t) (h : Holds env p) (off : Unwritten p es) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | one step => exact linked_keeps step.path h off
  | join _ _ left right => exact (right off.right).trans (left off.left)

theorem inner {sh : Bool} {env : Environment base u} {m : BitVec 32}
    (run : Native env m tick s sh es t)
    (h : Holds env p) (off : Unwritten p es) : t.mem.cells p = s.mem.cells p := by
  unfold Native at run
  split at run
  · exact keepFrPow run h off
  · exact keepFft run h off

theorem frame_eq {env : Ambient a} (run : Verified a env es t)
    (h : Holds env.memory p) (free : ¬(scope base a.cpu).exclusive p) :
    t.mem.cells p = a.cpu.mem.cells p := by
  have off : Unwritten p es :=
    fun item hit bad => free ((run.accesses item hit).2.1 p bad)
  cases run.execution with
  | phases first one mid two last =>
    unfold joined at off
    exact (outer last h off.right).trans
      ((inner two h off.left.right).trans
      ((outer mid h off.left.left.right).trans
      ((inner one h off.left.left.left.right).trans
      (outer first h off.left.left.left.left))))

#print axioms outer
#print axioms inner
#print axioms frame_eq
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Cosets
