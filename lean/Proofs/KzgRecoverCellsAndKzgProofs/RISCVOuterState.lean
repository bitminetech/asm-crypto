import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterOps
import Proofs.KzgRecoverCellsAndKzgProofs.ShortDomain

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}
def run (b : Block) (s : CPU) := execute (code b) s
def events (b : Block) (s : CPU) := observations (code b) s

def main (s : CPU) :=
  ((bank s).top,(bank s).settings,(bank s).work,(bank s).result,(bank s).proofs,s.reg 26)

def expected (l : Layout) (u : CPU) : Address × Address × Address × Address × Address × Address :=
  ((stack u).body,l.settings,l.work + 8#64,l.result,l.proofs,l.work + 8#64 + 262144#64)

structure StateAt (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (s : CPU) : Prop where
  data : Domain l v (stack u) u.mem ys s.mem
  slots : Rows.Slots u s
  regs : main s = expected l u
  live : True

theorem StateAt.sp (h : StateAt l v u ys s) :
    s.reg 2 = (stack u).body := congrArg Prod.fst h.regs

theorem StateAt.work (h : StateAt l v u ys s) :
    s.reg 20 = l.work + 8#64 := congrArg (fun x => x.2.2.1) h.regs

theorem StateAt.ext (h : StateAt l v u ys s) :
    s.reg 26 = (area l v .extended).base := by
  rw [Arena.base]
  exact congrArg (fun x => x.2.2.2.2.2) h.regs

theorem StateAt.start (h : Scan.End c l v u ys s) : StateAt l v u ys s :=
  ⟨⟨⟨h.1.table,h.1.parsed,h.1.roots⟩,h.1.values,h.1.reduced,h.list.1⟩,
    h.1.slots,by rw [main,h.1.regs,h.1.ext,Arena.base];rfl,trivial⟩

def index (s : CPU) := s.mem.read64 (s.reg 2)

structure At (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (i : Nat)
    (s : CPU) : Prop extends StateAt l v u ys s where
  length : s.reg 8 = BitVec.ofNat 64 (absent v).size
  iter : index s = BitVec.ofNat 64 i
  short : s.reg 24 = (area l v .short).base
  missing : s.reg 27 = (area l v .missing).base

structure Head (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (i : Nat)
    (s : CPU) : Prop extends At l v u ys i s where
  digits : Holds l v (polynomial v i) s.mem

theorem StateAt.change {a : Arena.Area} (h : StateAt l v u ys s)
    (regs : main t = main s) (live : True)
    (f : Impact l v (stack u) a s.mem t.mem) (ok : a = .short ∨ a = .factor) :
    StateAt l v u ys t := by
  have r := h.data.table.room
  have fit := r.space.room
  exact ⟨h.data.change f ok,h.slots.keep fit ((f.locals r).sub (Entrance.split fit).savedLocal),
    regs.trans h.regs,live⟩

theorem localWord (room : Table.Room l v (stack u))
    (same : Unchanged s.mem t.mem (stack u).localFrame) :
    t.mem.read64 (stack u).body = s.mem.read64 (stack u).body := by
  have valid : (stack u).localFrame.Valid :=
    Crypto.HMACSHA256.stackRegion_valid _ _ (by
      have h := room.space.room
      unfold Stack.fits Stack.size at h
      omega)
  have bound : 0+8 ≤ (stack u).localFrame.bytes := by change _ ≤ 128;decide
  have w := Crypto.Kzg.BatchInverse.load_same _ valid _ bound same
  simp at w
  exact w

theorem localTrail (room : Table.Room l v (stack u)) (h : Descending.Trail c l v u r xs s) :
    Unchanged r.mem s.mem (stack u).localFrame := by
  induction h with
  | start => exact fun _ _ => rfl
  | test _ g b le _ ih => rw [(g.test b le).2.2];exact ih
  | back _ _ _ _ _ ih => rw [Descending.move,Descending.Control.advance];exact ih
  | multiply _ _ f ih | subtract _ _ f ih | negate _ _ f ih => exact ih.trans (f.locals room)

theorem At.descend (h : At l v u ys i s) (trail : Descending.Trail c l v u s xs t) :
    At l v u ys i t := by
  have r := h.data.table.room
  have f := trail.protect r
  have keep : Short.Stable l v s.mem t.mem :=
    fun a ne _ left right => f.other a ne right
  refine ⟨⟨h.data.keep (f.table h.data.table) keep,h.slots.keep r.space.room f.slots,
    ?_,trivial⟩,f.limit.trans h.length,
    ?_,f.ptr.trans h.short,f.base.trans h.missing⟩
  · rw [main,f.regs,f.ext]
    exact h.regs
  · have top : t.reg 2 = s.reg 2 := congrArg Registers.top f.regs
    have iter := h.iter
    rw [index,h.sp] at iter
    rw [index,top,h.sp,localWord r (localTrail r trail),iter]

#print axioms StateAt.sp
#print axioms StateAt.work
#print axioms StateAt.ext
#print axioms StateAt.start
#print axioms StateAt.change
#print axioms localWord
#print axioms localTrail
#print axioms At.descend
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
