import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPadReplay

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.Poly1305.RISCV64 (Op execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.RISCV64 (Instruction)

open Differences (pairs)
open Crypto.HMACSHA256.ARM64 (writeWords)

def cpu (s : CPU) := padOut s
def log (s : CPU) : Events := padTrace s

structure Start (ctx : Context) (r : Region) (s : CPU) : Prop where
  pc : s.pc = ctx.base + 1202#64
  dst : s.reg 24#5 = pairs r
  profile : ctx.profile ∈ riscvShaCalls
  image : Placed.Installed ctx.profile ctx.base s
  grants : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  write : ∀ i < 6, (Access.write (s.reg 24#5 + 824#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

variable {ctx : Context} {s t : CPU} {r : Region}

theorem Start.run (h : Start ctx r s) :
    PointArgs.Path ctx.profile ctx.base s (log s) (cpu s) := by
  exact pad_linked (ctx := ctx) h.profile s h.pc h.image h.grants h.write

theorem Start.state (h : Start ctx r s) :
    (cpu s).pc = ctx.base + 1220#64 ∧ (cpu s).reg 2 = s.reg 2 ∧
    (cpu s).mem = writeWords s.mem (pairs r + 824#64) (fun _ => 0#64) 6 := by
  obtain ⟨ram,last,keep⟩ := pad_effect s
  rw [h.dst] at ram
  refine ⟨?_,keep 2#5 (by simp [padKeep,zeroStart,Crypto.Kzg.VerifyImpl.RISCV64.zeroCycle];decide +kernel),ram⟩
  unfold cpu
  rw [last,h.pc,BitVec.add_assoc]
  rfl

theorem Start.trace (h : Start ctx r s) (g : Start ctx r t)
    (_stack : s.reg 2 = t.reg 2) : log s = log t :=
  (pad_same s t (h.pc.trans g.pc.symm) (h.dst.trans g.dst.symm)).1

theorem length (s : CPU) : (log s).length ≤ 26 := by
  exact (pad_same s s rfl rfl).2.le

#print axioms Start.run
#print axioms Start.state
#print axioms Start.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad
