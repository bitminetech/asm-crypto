import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterPlan
import Proofs.KzgRecoverCellsAndKzgProofs.SparseWrite

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

open Factors (StateAt main)

structure Frame (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu)
    : Prop extends StateAt l v u ys s where
  digits : Holds l v (full v) (byteView s.mem)
  limit : s.mem.readSize .q (s.regs.get .rsp + 8#64) = BitVec.ofNat 64 (absent v).size

theorem fromHead (h : Factors.Head l v u ys (absent v).size s) : Frame l v u ys s :=
  ⟨h.toStateAt,h.digits,h.iter⟩

structure Same (s t : Cpu) : Prop where
  regs : main t = main s
  live : t.ms = s.ms

theorem Same.sp (h : Same s t) : t.regs.get .rsp = s.regs.get .rsp := congrArg Prod.fst h.regs

theorem Frame.update (h : Frame l v u ys s) (k : Same s t)
    (f : Impact l v (stack u) .coefficients (byteView s.mem) (byteView t.mem)) :
    Frame l v u ys t := by
  have room := h.data.table.room
  have fit := room.space.room
  have limit := Short.absent_size room.ready
  have size : (full v).size ≤ 65 := by rw [Short.fullSize];omega
  have data : Domain l v (stack u) (byteView u.mem) ys (byteView t.mem) :=
    ⟨h.data.toData.change f (by decide),f.vector room (by decide) rfl h.data.values,
      f.reduced room (by decide) h.data.reduced,Short.gaps room f (by decide) h.data.gaps⟩
  have core : StateAt l v u ys t :=
    ⟨data,h.slots.keep fit ((f.locals room).sub (Entrance.split fit).savedLocal),
      k.regs.trans h.regs,k.live.trans h.live⟩
  refine ⟨core,h.digits.keep room size f (by decide),?_⟩
  have loc := FactorCall.location fit 8#64 (by decide)
  rw [k.sp,h.sp,Crypto.X86_64.byteView_read64]
  have eq := h.limit
  rw [h.sp,Crypto.X86_64.byteView_read64] at eq
  exact (Crypto.BlsPairingCheck.keep_word (a := (stack u).body + 8#64)
    (fun q hit => f.locals room q (loc.2 q hit)) loc.1).trans eq

structure Filled (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (i : Nat)
    (s : Cpu) : Prop extends Frame l v u ys s where
  values : VectorAt l v .coefficients (byteView s.mem) (sparse v i)

#print axioms fromHead
#print axioms Same.sp
#print axioms Frame.update
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
