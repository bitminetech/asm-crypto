import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideStep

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

theorem destination (l : Layout) (v : Input) (i : Nat) :
    (area l v .coefficients).base + (BitVec.ofNat 64 i <<< 11) = (target l v i).base := by
  change _ = (area l v .coefficients).base + BitVec.ofNat 64 (32 * (64 * i))
  rw [BitVec.ofNat_mul,BitVec.ofNat_mul]
  bv_omega

attribute [local irreducible] move full sparse

abbrev Permit (c : Context) (s : State) := Factors.Permit c .stride s
abbrev Args (c : Context) (p q : Address) (s : State) := Factors.Args c .stride p q s

structure Placed (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (s : State) : Prop extends Filled l v u ys i s where
  ix : index s = BitVec.ofNat 64 i
  addr : Args c (digit l v i).base (target l v i).base s

theorem Tested.place (h : Tested c l v u ys i s) (hi : i < (full v).size) :
    Placed c l v u ys i (move .args s) := by
  obtain ⟨k,m,ix,pc,src,dst⟩ := args s
  refine ⟨h.toFilled.move (fixed k) m,ix.trans h.ix,⟨?_,?_,?_⟩⟩
  · rw [pc,h.pc,if_pos hi,BitVec.add_assoc];rfl
  · change (move .args s).readReg64 .x10 = _
    rw [src,h.ix,h.short,Short.address]
  · change (move .args s).readReg64 .x11 = _
    rw [dst,h.ix,h.dst,destination]

abbrev Copy (c : Context) (l : Layout) (v : Input) (i : Nat) (s : State) (xs : Log) (t : State) :=
  Factors.Copy .stride c (digit l v i).base (target l v i).base s xs t

theorem Placed.write (h : Placed c l v u ys i s) (hi : i < (full v).size)
    (a : Copy c l v i s xs t) :
    Filled l v u ys (i+1) t ∧ index t = BitVec.ofNat 64 i ∧ t.pc = c.base + 712#64 := by
  have room := h.data.table.room
  have data : Transfer.Copied (digit l v i).base (target l v i).base 32 s.mem t.mem := by
    exact a.data
  have k := fixed (Factors.keep a)
  obtain ⟨out,result⟩ := Short.stride room hi h.digits h.values data
  exact ⟨⟨h.toFrame.update k.toSame out,result,k.dst.trans h.dst⟩,
    (a.index rfl).trans h.ix,a.pc⟩

#print axioms destination
#print axioms Tested.place
#print axioms Placed.write
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
