import Proofs.KzgVerifyCellKzgProofBatch.RISCVJourneyUnpublished
import Proofs.KzgVerifyCellKzgProofBatch.PacketPreserve
import Proofs.KzgVerifyCellKzgProofBatch.RISCVFinish

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.BlsPairingCheck.RISCV64 (Call buffers memory Allowed instructionBound)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
variable {z y : CPU} {p : Address}
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}


open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
variable {child : Call (CellRoutine.target Finish.site c.base)}

theorem Check.stackInside (d : Check c l v z s child) :
    Within (Crypto.BlsPairingCheck.RISCV64.stack child.cpu).full (stack z).full := by
  have sp := d.fields.2.2.2.1
  have eq : (Crypto.BlsPairingCheck.RISCV64.stack child.cpu).full =
      regionSlice (stack z).full 0 3952 := by
    change (⟨child.cpu.reg 2 - 3952#64,3952⟩ : Region) =
      ⟨z.reg 2 - 4064#64 + 0#64,3952⟩
    rw [sp]
    change (⟨z.reg 2 - 288#64 + 176#64 - 3952#64,3952⟩ : Region) = _
    congr 1
    bv_omega
  rw [eq]
  exact regionSlice_inside _ _ _ (Stack.valid d.room.space.room) (by change 0 + 3952 ≤ 4064; decide)

theorem Check.outside (d : Check c l v z s child)
    (pkt : Packet (Assembly.pairs (l.scratch v)) s.mem v a)
    {out : CPU} (res : child.Result out) (q : Address) (held : child.sc.protected q)
    (free : ¬(stack z).full.Contains q) (away : ¬(l.scratch v).Contains q)
    (miss : ¬l.out.Contains q) :
    out.mem.cells q = s.mem.cells q := by
  have args := (d.call pkt).args
  have w := d.room.space.valid.workspace d.room.ready.space
  have space := w.space
  have scratch := w.usable 269864 4608 (by decide) (by omega)
  have safe : ¬BlsPairingCheck.written (buffers child.cpu)
      (Crypto.BlsPairingCheck.RISCV64.stack child.cpu).full q := by
    rw [args]
    rintro (hit | hit | hit)
    · exact miss hit
    · exact away (scratch.inside q hit)
    · exact free (d.stackInside q hit)
  refine (res.published.frame q held safe).trans ?_
  rw [d.cpu]
  exact d.here.stackOnly q free

#print axioms Check.stackInside
#print axioms Check.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
