import Proofs.KzgG1Fft.ARMSession

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem args_ok (op : Site) :
    Crypto.Poly1305.ARM64.checkStraightLine wrapper (startPC op) (arguments op) = true := by
  cases op
  · exact rfl
  · exact fragments.productArgsOK
  · exact fragments.negArgsOK
  · exact fragments.diffArgsOK
  · exact fragments.sumArgsOK

theorem jump_ok (op : Site) :
    Crypto.Poly1305.ARM64.decodeAt wrapper (site op) = some (callAt (site op) (delta op)) := by
  cases op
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
  have live := pre.2.2.2.1.trans h.mark.regs.live
  have path : w.Parent b s (decodedEvents (arguments op) s) (prepared op s) :=
    a.path (args_ok op) h.mark.pc live
  exact path.append (jump (jump_ok op) (.call _) pc (by cases op <;> decide)
    (path.keeps_code a.code) live ((call_transfer w.base op _ pc).2.2.2.2.1.trans live))

#print axioms call_path
end Session

end Crypto.Kzg.G1Fft.ARM64
