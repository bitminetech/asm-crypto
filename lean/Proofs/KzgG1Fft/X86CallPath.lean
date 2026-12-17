import Proofs.KzgG1Fft.X86Session

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}
open Crypto.BlsG1Mul.Standard.X86_64 (callAt)

namespace Session
variable {w : Session} {b : Bool} {op : Site}

theorem args_ok (adx : Bool) (op : Site) :
    checkFragment adx (startPC op) (arguments adx op) = true := by
  cases op
  · exact rfl
  · exact (fragments adx).productArgsOK
  · exact (fragments adx).negArgsOK
  · exact (fragments adx).diffArgsOK
  · exact (fragments adx).sumArgsOK

theorem jump_ok (adx : Bool) (op : Site) :
    decodeAt adx (site op) = some (callAt (site op) (delta adx op)) := by
  cases op
  · exact (fragments adx).canonicalCallOK
  · exact (fragments adx).productCallOK
  · exact (fragments adx).negCallOK
  · exact (fragments adx).diffCallOK
  · exact (fragments adx).sumCallOK

theorem call_path (h : w.At b s (.args op c))
    (target : canonical (receiver w.adx w.base op) = true) (room : 8 ≤ w.frame.child) :
    w.Parent b s (callEvents w.adx op s) (entered w.adx w.base op (prepared w.adx op s)) := by
  have a := h.active.ready
  have pre := prepare_effect w.adx op s h.mark.regs.live
  have pc : (prepared w.adx op s).rip = w.base + word (site op) :=
    pre.positioned h.mark.pc
  have live := pre.2.2.2.2.2.2.1
  have lo := (a.pointers h.mark.regs (i := 0) (by decide)).1
  simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at lo
  have hi := (a.pointers h.mark.regs (i := 8) (by decide)).1
  have path : w.Parent b s (parentTrace (arguments w.adx op) s) (prepared w.adx op s) :=
    a.path (args_ok w.adx op) h.mark.pc (args_grants w.adx op h.mark.regs.live lo hi) live
  rw [receiver_delta] at target
  refine path.append (child_call_replay (prepared w.adx op s) (site op) (delta w.adx op)
    pc live target (a.keep path).code a.rights (jump_ok w.adx op)
    ?_ (by cases op <;> decide) ?_)
  · cases w.adx <;> cases op <;> decide +kernel
  · unfold prepared
    rw [pre.2.2.2.2.1,h.mark.regs.stack]
    rintro _ ⟨j,hj,rfl⟩
    have u := Crypto.Kzg.BatchInverse.Scratch.link w.layout.good room
    exact a.write _ (.inr (u.area w.layout.good _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ u.valid j hj)))

#print axioms call_path
end Session

end Crypto.Kzg.G1Fft.X86_64
