import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStrideStep
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStrideMove

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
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

open Short (full sparse target)
open Arena (VectorAt)

theorem destination (l : Layout) (v : Input) (i : Nat) :
    (area l v .coefficients).base + (BitVec.ofNat 64 i <<< 11) = (target l v i).base := by
  change _ = (area l v .coefficients).base + BitVec.ofNat 64 (32 * (64 * i))
  rw [BitVec.ofNat_mul,BitVec.ofNat_mul]
  bv_omega

attribute [local irreducible] move full sparse

structure Permit (c : Context) (s : CPU) : Prop where
  image : Installed c s
  rights : Move.supply c 4 s

structure Args (c : Context) (p q : Address) (s : CPU) : Prop where
  pc : s.pc = c.base + 706#64
  src : s.reg 14 = p
  dst : s.reg 13 = q
  count : s.reg 15 = 32#64

theorem Args.cursor {p q} (h : Args c p q s) (a : Permit c s) : Move.Cursor .coefficient c p q 4 s :=
  ⟨h.pc,a.image,h.src,h.dst,by rw [h.count];rfl⟩

structure Placed (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (i : Nat) (s : CPU) : Prop extends Filled l v u ys i s where
  ix : index s = BitVec.ofNat 64 i
  addr : Args c (digit l v i).base (target l v i).base s

theorem Tested.place (h : Tested c l v u ys i s) (hi : i < (full v).size) :
    Placed c l v u ys i (move .args s) := by
  obtain ⟨k,m,ix,pc,src,dst,count⟩ := args s
  refine ⟨h.toFilled.move (fixed k) m,ix.trans h.ix,⟨?_,?_,?_,count⟩⟩
  · rw [pc,h.pc,if_pos hi,BitVec.add_assoc];rfl
  · rw [src,h.ix,h.short,Short.address]
  · rw [dst,h.ix,h.dst,destination]

abbrev Copy (c : Context) (l : Layout) (v : Input) (i : Nat) (s : CPU) (xs : Log) (t : CPU) :=
  Move.Counted .coefficient c (digit l v i).base (target l v i).base 4 s xs t

theorem Placed.write (h : Placed c l v u ys i s) (hi : i < (full v).size)
    (a : Copy c l v i s xs t) :
    Filled l v u ys (i+1) t ∧ index t = BitVec.ofNat 64 i ∧ t.pc = c.base + 722#64 := by
  have room := h.data.table.room
  have data : Transfer.Copied (digit l v i).base (target l v i).base 32 s.mem t.mem := by
    rw [a.data]
    exact Transfer.moved (n := 4) (Short.strideFits room hi) _
  have k : Keep s t := by
    apply fixed
    obtain ⟨p,q,d,e,f,g,j,n,y⟩ := a.keep
    exact ⟨p,q,d,e,f,g,j,n,y,a.index.1,a.index.2.1,a.index.2.2,a.count⟩
  obtain ⟨out,result⟩ := Short.stride room hi h.digits h.values data
  exact ⟨⟨h.toFrame.update k.toSame out,result,k.dst.trans h.dst⟩,
    a.outer.trans h.ix,a.pc⟩

#print axioms destination
#print axioms Args.cursor
#print axioms Tested.place
#print axioms Placed.write
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
