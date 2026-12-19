import Proofs.BlsPairingCheck.ARMPorts
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record Acc Unchanged AtEntry)
open Crypto.BlsMillerLoop.ARM64 (Returned)
open Crypto.HMACSHA256 (stackRegion)

variable {s t : Arm64.State} {l : Layout} {base : Word} {st : Stack} {ys : List BlsMillerLoop.Pair}
  {answer : Bool} {xs : List Pair} {f : EthLib.Cryptography.Bls.Fp12}

theorem returned_miller (h : BlsMillerLoop.ARM64.Outcome s t ys) : Returned s t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.link,h.abi.stack,h.live⟩

theorem MillerArgs.same (h : MillerArgs l ys.length s) (g : MillerArgs l ys.length t)
    (small : ys.length ≤ 4) (pc : s.pc = t.pc)
    (sp : s.sp = t.sp)
    (link : s.readReg64 .lr = t.readReg64 .lr) : BlsMillerLoop.ARM64.SamePublic s t :=
  ⟨pc,sp,link,(h.buffers small).trans (g.buffers small).symm⟩

theorem MillerArgs.entry (h : MillerArgs l ys.length s) (scan : Scan l answer xs (memory s) f ys) :
    AtEntry (BlsMillerLoop.ARM64.buffers s) (memory s) ys := by
  rw [h.buffers scan.balance.size]
  exact scan.miller

theorem MillerArgs.result (h : MillerArgs l ys.length s)
    (frame : Frame l st.full) (fits : st.fits) (room : 2912 ≤ st.depth)
    (top : s.sp = st.child) (pos : 0 < ys.length) (small : ys.length ≤ 4)
    (r : BlsMillerLoop.ARM64.Outcome s t ys) :
    Returned s t ∧ Impact l st (memory s) (memory t) ∧
    Acc (memory t) l.temp (BlsMillerLoop.reference ys) ∧
    Unchanged (memory s) (memory t) (record l.work) := by
  have loc : (BlsMillerLoop.ARM64.stack s).full = stackRegion st.child 2912 := by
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

end Crypto.BlsPairingCheck.ARM64
