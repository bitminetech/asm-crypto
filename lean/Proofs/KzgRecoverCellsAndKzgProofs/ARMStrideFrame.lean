import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterPlan
import Proofs.KzgRecoverCellsAndKzgProofs.SparseWrite

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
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

open Short (full sparse target)
open Arena (VectorAt)

open Factors (StateAt main)

structure Frame (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State)
    : Prop extends StateAt l v u ys s where
  digits : Holds l v (full v) s.mem
  limit : s.readReg64 .x26 = BitVec.ofNat 64 (absent v).size
  short : s.readReg64 .x28 = (area l v .short).base

theorem fromHead (h : Factors.Head l v u ys (absent v).size s) : Frame l v u ys s :=
  ⟨h.toStateAt,h.digits,h.iter,h.short⟩

structure Same (s t : State) : Prop where
  regs : main t = main s
  live : t.status = s.status
  short : t.readReg64 .x28 = s.readReg64 .x28
  limit : t.readReg64 .x26 = s.readReg64 .x26

theorem Same.sp (h : Same s t) : t.sp = s.sp := congrArg Prod.fst h.regs

theorem Frame.update (h : Frame l v u ys s) (k : Same s t)
    (f : Impact l v (stack u) .coefficients s.mem t.mem) :
    Frame l v u ys t := by
  have room := h.data.table.room
  have fit := room.space.room
  have limit := Short.absent_size room.ready
  have size : (full v).size ≤ 65 := by rw [Short.fullSize];omega
  have data : Domain l v (stack u) u.mem ys t.mem :=
    ⟨h.data.toData.change f (by decide),f.vector room (by decide) rfl h.data.values,
      f.reduced room (by decide) h.data.reduced,Short.gaps room f (by decide) h.data.gaps⟩
  have core : StateAt l v u ys t :=
    ⟨data,h.slots.keep fit ((f.locals room).sub (Entrance.split fit).savedLocal),
      k.regs.trans h.regs,k.live.trans h.live⟩
  exact ⟨core,h.digits.keep room size f (by decide),k.limit.trans h.limit,k.short.trans h.short⟩

structure Filled (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (i : Nat)
    (s : State) : Prop extends Frame l v u ys s where
  values : VectorAt l v .coefficients s.mem (sparse v i)
  dst : s.readReg64 .x27 = (area l v .coefficients).base

#print axioms fromHead
#print axioms Same.sp
#print axioms Frame.update
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
