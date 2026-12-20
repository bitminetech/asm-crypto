import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketSerial

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)



open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.X86_64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

variable {ctx : Context} {v : Input} {r : Region} {cfg : Address}
    {s t u : Cpu} {a : Batch} {e : Events}

inductive Run (ctx : Context) (v : Input) (r : Region) (cfg : Address) (s : Cpu) :
    Events → Cpu → Prop where
  | mk {e t} (h : Site ctx r cfg s) (ready : Ready r v.capacity v.blobs.size)
      (settings : Settings cfg (byteView s.mem) v.setup)
      (serial : Serial (h.child ready settings) e)
      (frame : ReturnedFrame (h.child ready settings) t)
      (actual : t = complete s) : Run ctx v r cfg s e t

theorem Run.result (run : Run ctx v r cfg s e u) (before : Copied v r (byteView s.mem) a) :
    u.rip = link ctx ∧ PointArgs.sp u = PointArgs.sp s + 8#64 ∧
    Flipped v r (byteView u.mem) a ∧ e.length ≤ 217 := by
  cases run with
  | mk h ready settings serial frame _ =>
    have eth : BlsG2Neg.EthLibResult (pointAt (byteView s.mem) (source s))
        (pointAt (byteView u.mem) (destination s)) := frame.result.ethlib
    rw [h.src,h.dst] at eth
    have neg : BlsG2Mul.Holds (byteView u.mem) (pairs r+152#64) (EthLib.Cryptography.Bls.G1.neg v.setup.g2Monomial[1]) := by
      apply Differences.setup_neg settings
      rw [Differences.addr r 152 288]
      exact eth
    refine ⟨frame.result.returns.trans h.ret,frame.result.stack,before.flip ready neg ?_,serial.bound⟩
    intro q hit away
    apply frame.outside q _ (fun bad => h.away q ⟨bad,hit⟩)
    change ¬(pointRegion (destination s)).Contains q
    rw [h.dst]
    exact away

theorem Site.pair (h : Site ctx r cfg s) (g : Site ctx r cfg t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Settings cfg (byteView s.mem) v.setup) (right : Settings cfg (byteView t.mem) v.setup) :
    ∃ e u z, Run ctx v r cfg s e u ∧ Run ctx v r cfg t e z := by
  obtain ⟨e,p,b⟩ := execute (h.child ready left)
  obtain ⟨l,q,c⟩ := execute (g.child ready right)
  have eq := p.same q ⟨h.src.trans g.src.symm,h.dst.trans g.dst.symm,
    stack,h.ret.trans g.ret.symm⟩
  refine ⟨e,complete s,complete t,.mk h ready left p b rfl,?_⟩
  rw [eq]
  exact .mk g ready right q c rfl

#print axioms Run.result
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Flip
