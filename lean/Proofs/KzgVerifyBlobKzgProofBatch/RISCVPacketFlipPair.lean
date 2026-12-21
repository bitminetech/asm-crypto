import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketAmbient

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready slot)

open Crypto.BlsG2Neg (pointRegion pointAt)
open Crypto.BlsG2Neg.RISCV64
open Differences (pairs Copied Flipped)
open Crypto.Kzg.VerifyKzgProof (setupAddress)
open Crypto.Kzg.TrustedSetupOfBytes (Settings)

variable {ctx : Context} {v : Input} {r : Region} {cfg : Address}
    {s t u : CPU} {a : Batch} {e : Events}

inductive Run (ctx : Context) (v : Input) (r : Region) (cfg : Address) (s : CPU) :
    Events → CPU → Prop where
  | mk {e t} (h : Site ctx r cfg s) (ready : Ready r v.capacity v.blobs.size)
      (settings : Settings cfg s.mem v.setup)
      (serial : Serial (clipped (h.child ready settings)) e)
      (frame : Resumed (h.child ready settings) t)
      (actual : FullPath (target ctx) s e t) : Run ctx v r cfg s e t

theorem Run.result (run : Run ctx v r cfg s e u) (before : Copied v r s.mem a) :
    u.pc = link ctx ∧ u.reg 2 = s.reg 2 ∧
    Flipped v r u.mem a ∧ e.length ≤ 359 := by
  cases run with
  | mk h ready settings serial frame _ =>
    have eth : BlsG2Neg.EthLibResult (pointAt s.mem (source s))
        (pointAt u.mem (destination s)) := frame.negation
    rw [h.src,h.dst] at eth
    have neg : BlsG2Mul.Holds u.mem (pairs r+152#64) (EthLib.Cryptography.Bls.G1.neg v.setup.g2Monomial[1]) := by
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
    (ready : Ready r v.capacity v.blobs.size) (stack : s.reg 2 = t.reg 2)
    (left : Settings cfg s.mem v.setup) (right : Settings cfg t.mem v.setup) :
    ∃ e u z, Run ctx v r cfg s e u ∧ Run ctx v r cfg t e z := by
  obtain ⟨e,u,p,b,path⟩ := restore (h.child ready left)
  obtain ⟨l,z,q,c,other⟩ := restore (g.child ready right)
  have eq := p.same q ⟨h.src.trans g.src.symm,h.dst.trans g.dst.symm,
    stack,h.ret.trans g.ret.symm⟩
  refine ⟨e,u,z,.mk h ready left p b path,?_⟩
  rw [eq]
  exact .mk g ready right q c other

#print axioms Run.result
#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Flip
