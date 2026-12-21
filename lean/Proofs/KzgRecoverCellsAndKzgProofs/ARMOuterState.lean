import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterOps
import Proofs.KzgRecoverCellsAndKzgProofs.ShortDomain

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
def run (b : Block) (s : State) := runDecoded (code b) s
def events (b : Block) (s : State) := decodedEvents (code b) s

def main (s : State) :=
  ((bank s).top,(bank s).settings,(bank s).work,(bank s).result,(bank s).proofs)

def expected (l : Layout) (u : State) : Address × Address × Address × Address × Address :=
  ((stack u).body,l.settings,l.work + 8#64,l.result,l.proofs)

structure StateAt (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (s : State) : Prop where
  data : Domain l v (stack u) u.mem ys s.mem
  slots : Rows.Slots u s
  regs : main s = expected l u
  live : s.status = .Running

theorem StateAt.sp (h : StateAt l v u ys s) :
    s.sp = (stack u).body := congrArg Prod.fst h.regs

theorem StateAt.work (h : StateAt l v u ys s) :
    s.readReg64 .x22 = l.work + 8#64 := congrArg (fun x => x.2.2.1) h.regs

theorem StateAt.start (h : Scan.End c l v u ys s) : StateAt l v u ys s :=
  ⟨⟨⟨h.1.table,h.1.parsed,h.1.roots⟩,h.1.values,h.1.reduced,h.list.1⟩,
    h.1.slots,by rw [main,h.1.regs];rfl,h.1.live⟩

def index (s : State) := s.readReg64 .x26

structure At (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (i : Nat)
    (s : State) : Prop extends StateAt l v u ys s where
  length : s.mem.read64 (Short.amount l v) = BitVec.ofNat 64 (absent v).size
  iter : index s = BitVec.ofNat 64 i
  short : s.readReg64 .x28 = (area l v .short).base

structure Head (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (i : Nat)
    (s : State) : Prop extends At l v u ys i s where
  digits : Holds l v (polynomial v i) s.mem

theorem StateAt.change {a : Arena.Area} (h : StateAt l v u ys s)
    (regs : main t = main s) (live : t.status = .Running)
    (f : Impact l v (stack u) a s.mem t.mem) (ok : a = .short ∨ a = .factor) :
    StateAt l v u ys t := by
  have r := h.data.table.room
  have fit := r.space.room
  exact ⟨h.data.change f ok,h.slots.keep fit ((f.locals r).sub (Entrance.split fit).savedLocal),
    regs.trans h.regs,live⟩


theorem At.descend (h : At l v u ys i s) (trail : Descending.Trail c l v u s xs t) :
    At l v u ys i t := by
  have r := h.data.table.room
  have f := trail.protect r
  have keep : Short.Stable l v s.mem t.mem :=
    fun a ne _ left right => f.other a ne left
  refine ⟨⟨h.data.keep (f.table h.data.table) keep,h.slots.keep r.space.room f.slots,
    ?_,f.live.trans h.live⟩,(Short.amountKeep r keep).trans h.length,
    f.outer.trans h.iter,f.ptr.trans h.short⟩
  · rw [main,f.regs]
    exact h.regs

#print axioms StateAt.sp
#print axioms StateAt.work
#print axioms StateAt.start
#print axioms StateAt.change
#print axioms At.descend
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
