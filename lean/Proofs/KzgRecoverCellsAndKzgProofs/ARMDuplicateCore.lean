import Proofs.KzgRecoverCellsAndKzgProofs.ARMDuplicateOps
import Proofs.KzgRecoverCellsAndKzgProofs.Duplicate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (firstBuffer workBuffer coeffBlock Both)
open Arena (VectorAt)
variable {b : Block} {y : Pipeline.Block}

open Factors (main expected)

structure Core (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State) : Prop where
  data : Short.Data l v (stack u) u.mem ys s.mem
  slots : Rows.Slots u s
  regs : main s = expected l u
  live : s.status = .Running

theorem Core.sp (h : Core l v u ys s) : s.sp = (stack u).body := congrArg Prod.fst h.regs

theorem Core.work (h : Core l v u ys s) :
    s.readReg64 .x22 = l.work + 8#64 :=
  congrArg (fun x => x.2.2.1) h.regs

theorem Core.update {a : Arena.Area} (h : Core l v u ys s) (eq : main t = main s)
    (live : t.status = .Running) (f : Impact l v (stack u) a s.mem t.mem) (ne : a ≠ .roots) :
    Core l v u ys t := by
  have room := h.data.table.room
  have fit := room.space.room
  exact ⟨h.data.change f ne,h.slots.keep fit ((f.locals room).sub (Entrance.split fit).savedLocal),
    eq.trans h.regs,live⟩

structure Before (b : Block) (c : Context) (l : Layout) (v : Input) (u : State)
    (ys : List CosetEvals) (y : Pipeline.Block) (s : State) : Prop extends Core l v u ys s where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset b)
  both : Both l v s.mem y
  source : s.readReg64 .x27 = firstBuffer l v
  dest : b = .shifted → s.readReg64 .x28 = workBuffer l v

theorem beginForward (h : Stride.End c l v u ys s) :
    Before .forward c l v u ys (Arena.permuted v ys.toArray) s :=
  ⟨⟨h.data.toData,h.slots,h.regs,h.live⟩,h.pc,⟨h.values,h.data.values⟩,h.dst,by intro h;cases h⟩

#print axioms Core.sp
#print axioms Core.work
#print axioms Core.update
#print axioms beginForward
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
