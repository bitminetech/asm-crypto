import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketCountOps

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount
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

open Differences (pairs Sums Counted)

structure Start (ctx : Context) (r : Region) (s : CPU) : Prop where
  pc : s.pc = ctx.base + 1026#64
  work : s.reg 21 = r.base + 8#64
  profile : ctx.profile ∈ riscvShaCalls
  image : Placed.Installed ctx.profile ctx.base s
  grants : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  data : DataGrants (ops.map core) s

variable {ctx : Context} {s t : CPU} {r : Region} {v : Input} {a : Batch}

theorem Start.run (h : Start ctx r s) :
    PointArgs.Path ctx.profile ctx.base s (log s) (cpu s) := by
  have path := Placed.fragment_replay (linked h.profile) h.pc h.image h.grants h.data
  rw [Crypto.AES128CTR.RISCV64.run_core] at path
  exact path

theorem Start.state (h : Start ctx r s) :
    (cpu s).pc = ctx.base + 1044#64 ∧ (cpu s).reg 2 = s.reg 2 ∧
    (cpu s).reg 24 = pairs r ∧ (cpu s).reg 21 = r.base + 8#64 ∧
    (cpu s).mem = s.mem.write64 (pairs r) 2#64 := by
  obtain ⟨last,sp,dst,work,ram⟩ := effect s
  have eq : s.reg 21 + 524928#64 = pairs r := by rw [h.work,BitVec.add_assoc];rfl
  rw [eq] at dst ram
  refine ⟨?_,sp,dst,work.trans h.work,ram⟩
  rw [last,h.pc,BitVec.add_assoc]
  rfl

theorem Start.trace (h : Start ctx r s) (g : Start ctx r t)
    (_stack : s.reg 2 = t.reg 2) : log s = log t := by
  have pc := h.pc.trans g.pc.symm
  have work := h.work.trans g.work.symm
  simp [CPU.reg] at work
  simp (config := {decide := true}) [log,ops,observations,ins,lift,add,li,
    Crypto.AES128CTR.RISCV64.Op.accesses,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,work]

theorem length (s : CPU) : (log s).length ≤ 5 := by
  change 5 ≤ 5
  decide

#print axioms Start.run
#print axioms Start.state
#print axioms Start.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount
