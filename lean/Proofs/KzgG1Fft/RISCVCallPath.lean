import Proofs.KzgG1Fft.RISCVSession

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem args_ok (op : Site) :
    Crypto.RISCV64.Linked.checkFragment referenceImages () (startPC op) (arguments op) = true := by
  cases op
  · exact rfl
  · exact fragments.productArgsOK
  · exact fragments.negArgsOK
  · exact fragments.diffArgsOK
  · exact fragments.sumArgsOK

theorem jump_ok (op : Site) :
    Crypto.RISCV64.Linked.checkFragment referenceImages () (site op) [linkedCall (delta op) (site op)] = true := by
  cases op
  all_goals rw [← call_bytes]
  · exact fragments.canonicalCallOK
  · exact fragments.productCallOK
  · exact fragments.negCallOK
  · exact fragments.diffCallOK
  · exact fragments.sumCallOK

theorem call_path (h : w.At b s (.args op c)) :
    w.Parent b s (callEvents op s) (entered op (prepared op s)) := by
  have a := h.active.ready
  have pre := prepare_effect op s
  have pc : (prepared op s).pc = w.base + word (site op) :=
    pre.positioned h.mark.pc
  have path : w.Parent b s (observations (arguments op) s) (prepared op s) :=
    a.path (args_ok op) h.mark.pc (args_grants op)
  exact path.append ((a.keep path).path (jump_ok op) pc ⟨rfl,trivial⟩)

#print axioms call_path
end Session

end Crypto.Kzg.G1Fft.RISCV64
