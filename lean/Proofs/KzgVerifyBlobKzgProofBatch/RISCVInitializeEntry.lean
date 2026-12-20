import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)


def Accesses (_ctx : Context) (s : CPU) := DataGrants (ops.map lower) s

attribute [local irreducible] cpu Entrance.cpu Entrance.opened
variable {ctx : Context} {s t u z : CPU} {v : Input} {e : Events}

theorem fromEntry (h : Entrance.Entry ctx v s) (r : Entrance.Run ctx v s e t true)
    (g : Accesses ctx t) : Start ctx t := by
  cases r.result with
  | accepted matched actual state pos =>
    have code := Placed.keeps_code r.path h.code h.entry
    exact ⟨⟨pos,h.profile,code.1,code.2,g⟩⟩

theorem Start.guard (h : Start ctx s) (count : (s.reg 23).toNat = v.blobs.size) :
    Loops.Guard .validate ctx.profile ctx.base 0 v.blobs.size (cpu s) := by
  have zero := congrArg BitVec.toNat h.zero
  have size := (congrArg BitVec.toNat h.count).trans count
  have image := Placed.keeps_code h.run h.code h.entry
  exact ⟨h.profile,h.pcAtLoop,zero,size,image.1,image.2,⟨(by intro eq; cases eq), (by intro eq; cases eq)⟩⟩

def first (s : CPU) := cpu (Entrance.opened s)
def Route (ctx : Context) (v : Input) (s : CPU) (e : Events) :=
  Path ctx.profile ctx.base s e (first s) ∧
    e.length ≤ Entrance.count .save + Entrance.Bound + 29 ∧
    Loops.Guard .validate ctx.profile ctx.base 0 v.blobs.size (first s)

theorem route (h : Entrance.Entry ctx v s) (r : Entrance.Run ctx v s e t true)
    (g : Accesses ctx t) : Route ctx v s (e ++ log t) := by
  have start := fromEntry h r g
  cases r.result with
  | accepted matched actual state pos =>
    have sz : (t.reg 23).toNat = v.blobs.size := (congrArg BitVec.toNat state.count).trans h.blobs
    have guard := start.guard (v := v) sz
    unfold Route first
    rw [← actual]
    refine ⟨r.path.append start.run,?_,guard⟩
    rw [List.length_append,length]
    exact Nat.add_le_add_right r.bound _

#print axioms fromEntry
#print axioms Start.guard
#print axioms route
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
