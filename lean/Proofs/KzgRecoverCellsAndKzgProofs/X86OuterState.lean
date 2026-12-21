import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterOps
import Proofs.KzgRecoverCellsAndKzgProofs.ShortDomain

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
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
def run (b : Block) (s : Cpu) := execute (code b) s
def events (b : Block) (s : Cpu) := rangeEvents (code b) s

def main (s : Cpu) :=
  ((bank s).top,(bank s).settings,(bank s).work,(bank s).result,(bank s).proofs)

def expected (l : Layout) (u : Cpu) : Address × Address × Address × Address × Address :=
  ((stack u).body,l.settings,l.work + 8#64,l.result,l.proofs)

structure StateAt (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) : Prop where
  data : Domain l v (stack u) (byteView u.mem) ys (byteView s.mem)
  slots : Rows.Slots u s
  regs : main s = expected l u
  live : s.ms = none

theorem StateAt.sp (h : StateAt l v u ys s) :
    s.regs.get .rsp = (stack u).body := congrArg Prod.fst h.regs

theorem StateAt.work (h : StateAt l v u ys s) :
    s.regs.get .r13 = l.work + 8#64 := congrArg (fun x => x.2.2.1) h.regs

theorem StateAt.start (h : Scan.End c l v u ys s) : StateAt l v u ys s :=
  ⟨⟨⟨h.1.table,h.1.parsed,h.1.roots⟩,h.1.values,h.1.reduced,h.list.1⟩,
    h.1.slots,by rw [main,h.1.regs];rfl,h.1.live⟩

def index (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 8#64)

structure At (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (i : Nat)
    (s : Cpu) : Prop extends StateAt l v u ys s where
  length : s.mem.readSize .q (s.regs.get .rsp + 24#64) = BitVec.ofNat 64 (absent v).size
  iter : index s = BitVec.ofNat 64 i

structure Head (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (i : Nat)
    (s : Cpu) : Prop extends At l v u ys i s where
  digits : Holds l v (polynomial v i) (byteView s.mem)

theorem StateAt.change {a : Arena.Area} (h : StateAt l v u ys s)
    (regs : main t = main s) (live : t.ms = none)
    (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem)) (ok : a = .short ∨ a = .factor) :
    StateAt l v u ys t := by
  have r := h.data.table.room
  have fit := r.space.room
  exact ⟨h.data.change f ok,h.slots.keep fit ((f.locals r).sub (Entrance.split fit).savedLocal),
    regs.trans h.regs,live⟩


theorem At.descend (h : At l v u ys i s) (trail : Descending.Trail c l v u s xs t) :
    At l v u ys i t := by
  have r := h.data.table.room
  have f := trail.protect r h.sp
  have keep : Short.Stable l v (byteView s.mem) (byteView t.mem) :=
    fun a ne _ left right => f.other a ne left
  refine ⟨⟨h.data.keep (f.table h.data.table) keep,h.slots.keep r.space.room f.slots,
    ?_,f.live.trans h.live⟩,f.limit.trans h.length,
    f.outer.trans h.iter⟩
  · rw [main,f.regs]
    exact h.regs

#print axioms StateAt.sp
#print axioms StateAt.work
#print axioms StateAt.start
#print axioms StateAt.change
#print axioms At.descend
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
