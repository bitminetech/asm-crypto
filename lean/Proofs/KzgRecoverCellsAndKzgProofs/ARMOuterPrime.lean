import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterSeed

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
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


def literal (c : Context) := c.base + 5840#64

structure Primed (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State) : Prop
    extends StateAt l v u ys s where
  length : s.mem.read64 (Short.amount l v) = BitVec.ofNat 64 (absent v).size
  short : s.readReg64 .x28 = (area l v .short).base

structure Seed (c : Context) (s : State) : Prop extends Access c .seed s where
  grant : s.mem.canWrite (place s) 8 = true

abbrev StartArgs (c : Context) (l : Layout) (v : Input) (s : State) :=
  Args c .one (literal c) (digit l v 0).base s

attribute [local irreducible] run

theorem Seed.prime (a : Seed c s) (h : Scan.End c l v u ys s) :
    Primed l v u ys (run .seed s) ∧ StartArgs c l v (run .seed s) := by
  have init := StateAt.start h
  have ptr : s.readReg64 .x22 + 1576960#64 = (area l v .short).base := by
    rw [init.work,Arena.base];rfl
  have number : s.readReg64 .x15 = BitVec.ofNat 64 (absent v).size := by
    rw [← h.list.2,BitVec.ofNat_toNat];simp
  obtain ⟨main,live,m,short,src,dst,pc⟩ := seed s a.grant
  have addr : place s = Short.amount l v := by
    rw [place,init.work,Short.amount,Arena.base,BitVec.add_assoc]
    change _ = l.work + 8#64 + 1581056#64 + 1016#64
    bv_omega
  rw [addr] at m
  have r := init.data.table.room
  have impact : Impact l v (stack u) .missing s.mem (run .seed s).mem := by
    rw [m]
    exact Gap.write r (j := 127) (by decide) _
  obtain ⟨data,eq⟩ := Short.amountStore init.data (s.readReg64 .x15)
  have slots := init.slots.keep r.space.room ((impact.locals r).sub (Entrance.split r.space.room).savedLocal)
  refine ⟨⟨⟨by rw [m];exact data,slots,main.trans init.regs,live.trans init.live⟩,
    by rw [m,eq,number],short.trans ptr⟩,⟨?_,?_,dst.trans (ptr.trans (Short.first l v))⟩⟩
  · rw [pc,h.2,BitVec.add_assoc];rfl
  · change (run .seed s).readReg64 .x11 = _
    rw [src,h.2,BitVec.add_assoc];rfl

#print axioms Seed.prime
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
