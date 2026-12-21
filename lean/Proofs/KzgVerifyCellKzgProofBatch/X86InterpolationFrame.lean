import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationRun
import Proofs.KzgComputeCells.X86Frame

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4600000
namespace Crypto.Kzg.Interpolate.X86_64
open X86
open Crypto.X86_64 (Event)
open Crypto.Baseline (Address)
open Crypto.Kzg.ComputeCells.X86_64 (Holds Unwritten linked_keeps roots_keeps reversal_keeps fft_keeps)

theorem Scheduled.keeps {profile : Profile} {base : Address} {a : Call profile base}
    {env : Environment a.ready} {out : Cpu} {p : Address}
    {es : List Event}
    (run : Scheduled a env es out) (h : Holds env p) (off : Unwritten p es) :
    out.mem.read p = a.cpu.mem.read p := by
  cases run with
  | phases first root wrap bit third launch path =>
    exact (fft_keeps path.path h off.right).trans
       ((linked_keeps third.ran h off.left.right).trans
        ((reversal_keeps bit.ran (fun t s => h _ s) off.left.left.right).trans
         ((linked_keeps wrap.ran h off.left.left.left.right).trans
          ((roots_keeps root.ran h off.left.left.left.left.right).trans
           (linked_keeps first.ran h off.left.left.left.left.left)))))

#print axioms Scheduled.keeps
end Crypto.Kzg.Interpolate.X86_64
