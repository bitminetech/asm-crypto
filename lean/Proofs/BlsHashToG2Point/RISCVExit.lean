import Proofs.BlsHashToG2Point.RISCVBody

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : CPU} {e f : List (List Access)}

open Crypto.BlsXmd.ARM64 (Same)

structure Exit (l : Layout) (base : BitVec 64) (sc : BorrowScope) (c : Context) (top : BitVec 64)
    (a s : CPU) : Prop where
  pc : s.pc = base + 210#64
  stack : s.reg 2 = top
  ready : ReadyToBranch base s
  frame : Footprint l (a.reg 2) 3088 a.mem s.mem (if s.reg 10#5 = 0#64 then .success else .failure)
  saved : Same (Crypto.BlsFp2Sgn0.RISCV64.execute RISCV64.capture a).mem s.mem (stackRegion (a.reg 2) 112)
  answer : Answer l s.mem (s.reg 10#5)
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4

theorem Body.exit (h : Body base sc g msg dst a e s) (p : Initial base sc g msg dst a) :
    Exit l base sc c top a s := by
  cases h with
  | run _ x y _ z =>
    have frame := expansion_frame y p.hashFrame
    have loaded := p.continueWith x y
    have live := loaded.ready z.frame
    have all := Footprint.join (save := 112) (d := 2976) p.inputs.room p.topEq x.frame (frame.compose z.frame)
    have saved := Footprint.after_header (save := 112) (d := 2976) p.inputs.room p.topEq
      (x.saved.compose (frame.compose z.frame))
    have abi := y.result.abi
    refine ⟨z.pc,z.stack,live,all,saved,z.answer,?_,?_⟩
    · exact z.gp.trans (abi.gp.trans x.gp)
    · exact z.tp.trans (abi.tp.trans x.tp)

theorem Exit.failure (h : Exit l base sc c top a s) (p : Initial base sc g msg dst a)
    (separate : l.work.Disjoint (BlsG2Double.pointRegion l.point)) (nonzero : s.reg 10#5 ≠ 0#64) :
    Same a.mem s.mem (BlsG2Double.pointRegion l.point) := by
  have frame := h.frame
  rw [if_neg nonzero] at frame
  exact frame.no_commit p.inputs.room separate

#print axioms Body.exit
#print axioms Exit.failure

end Crypto.BlsHashToG2Point.RISCV64.Stages
