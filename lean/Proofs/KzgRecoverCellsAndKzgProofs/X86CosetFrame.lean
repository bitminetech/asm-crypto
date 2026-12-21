import Proofs.KzgRecoverCellsAndKzgProofs.X86FourierRun
import Proofs.KzgCosetFft.X86Equal
import Proofs.KzgComputeCells.X86Frame
import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationKeep

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Cosets
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.CosetFft.X86_64
open Crypto.Kzg.ComputeCells.X86_64 (Holds Unwritten linked_keeps fft_keeps)
open private Crypto.Kzg.Interpolate.X86_64.shift_keeps from Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationKeep
open Crypto.Kzg.Interpolate.X86_64 (shift_keeps)

variable {profile : Profile} {base p : Address} {s u t : Cpu} {tick : Nat} {es : Trace}
  {a b : Call profile base}

theorem outer {c : Invocation profile base u} {env : Environment c}
    (run : Wrap (c := c) env tick s es t) (h : Holds env p) (off : Unwritten p es) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | one step => exact linked_keeps step.path h off
  | join _ _ left right => exact (right off.right).trans (left off.left)

theorem inner {sh : Bool} {c : Invocation profile base u} {env : Environment c}
    (run : Native c env tick s sh es t)
    (h : Holds env p) (off : Unwritten p es) : t.mem.read p = s.mem.read p := by
  unfold Native at run
  split at run
  · obtain ⟨_,path⟩ := run
    exact shift_keeps path h off
  · obtain ⟨_,path⟩ := run
    exact fft_keeps path h off

theorem frame_eq {env : Environment a.ready} (run : Verified a env es t)
    (h : Holds env p) (free : ¬(scope profile base a.cpu).exclusive p) :
    t.mem.read p = a.cpu.mem.read p := by
  have off : Unwritten p es :=
    fun item hit bad => free ((run.accesses item hit).2.1 p bad)
  cases run.execution with
  | phases first one mid two last =>
    unfold joined at off
    exact (outer (c := a.ready) last h off.right).trans
      ((inner two h off.left.right).trans
      ((outer (c := a.ready) mid h off.left.left.right).trans
      ((inner one h off.left.left.left.right).trans
      (outer (c := a.ready) first h off.left.left.left.left))))

#print axioms outer
#print axioms inner
#print axioms frame_eq
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Cosets
