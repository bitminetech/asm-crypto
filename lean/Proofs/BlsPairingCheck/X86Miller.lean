import Proofs.BlsPairingCheck.X86Ports
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.X86Serial

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record Acc Unchanged AtEntry)
open Crypto.BlsMillerLoop.X86_64 (Returned)
open Crypto.HMACSHA256 (stackRegion)

variable {s t : X86.Cpu} {l : Layout} {base : Word} {st : Stack} {ys : List BlsMillerLoop.Pair}
  {answer : Bool} {xs : List Pair} {f : EthLib.Cryptography.Bls.Fp12}

theorem returned_miller (h : BlsMillerLoop.X86_64.Outcome s t ys) : Returned s t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.link,h.stack,h.live⟩

theorem MillerArgs.same (h : MillerArgs l ys.length s) (g : MillerArgs l ys.length t)
    (small : ys.length ≤ 4) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) : BlsMillerLoop.X86_64.SamePublic s t :=
  ⟨pc,sp,link,(h.buffers small).trans (g.buffers small).symm⟩

theorem MillerArgs.entry (h : MillerArgs l ys.length s) (scan : Scan l answer xs (memory s) f ys) :
    AtEntry (BlsMillerLoop.X86_64.buffers s) (memory s) ys := by
  rw [h.buffers scan.balance.size]
  exact scan.miller

theorem MillerArgs.result (h : MillerArgs l ys.length s)
    (frame : Frame l st.full) (fits : st.fits) (room : 2776 ≤ st.depth)
    (top : s.regs.get .rsp = st.child) (pos : 0 < ys.length) (small : ys.length ≤ 4)
    (r : BlsMillerLoop.X86_64.Outcome s t ys) :
    Returned s t ∧ Impact l st (memory s) (memory t) ∧
    Acc (memory t) l.temp (BlsMillerLoop.reference ys) ∧
    Unchanged (memory s) (memory t) (record l.work) := by
  have loc : (BlsMillerLoop.X86_64.stack s).full = stackRegion st.child 2776 := by
    rw [miller_stack,top]
  have out := r.acc
  have kept := r.frame
  rw [h.buffers small] at out kept
  refine ⟨returned_miller r,Impact.loop frame fits room loc pos small kept,out,?_⟩
  refine frame.loop_acc ?_ pos small kept
  rw [loc]
  exact Stack.child_in fits room

#print axioms returned_miller
#print axioms MillerArgs.same
#print axioms MillerArgs.entry
#print axioms MillerArgs.result

end Crypto.BlsPairingCheck.X86_64
