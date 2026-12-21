import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideStep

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

theorem destination (l : Layout) (v : Input) (i : Nat) :
    (area l v .coefficients).base + (BitVec.ofNat 64 i <<< 11) = (target l v i).base := by
  change _ = (area l v .coefficients).base + BitVec.ofNat 64 (32 * (64 * i))
  rw [BitVec.ofNat_mul,BitVec.ofNat_mul]
  bv_omega

attribute [local irreducible] move full sparse

abbrev Permit (c : Context) (s : Cpu) := Factors.Permit c .stride s
abbrev Args (c : Context) (p q : Address) (s : Cpu) := Factors.Args c .stride p q s

structure Placed (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends Filled l v u ys i s where
  ix : index s = BitVec.ofNat 64 i
  addr : Args c (digit l v i).base (target l v i).base s

theorem Tested.place (h : Tested c l v u ys i s) (hi : i < (full v).size) :
    Placed c l v u ys i (move .args s) := by
  obtain ⟨k,m,ix,pc,src,dst⟩ := args s h.live
  refine ⟨h.toFilled.move (fixed k) m,ix.trans h.ix,⟨?_,?_,?_⟩⟩
  · rw [pc,h.pc,if_pos hi,BitVec.add_assoc];rfl
  · change (move .args s).regs.get .rsi = _
    rw [src,h.ix,h.work,← Short.address,Arena.base]
    change _ = l.work + 8#64 + 1576960#64 + _
    bv_omega
  · change (move .args s).regs.get .rdi = _
    rw [dst,h.ix,h.work,← destination,Arena.base]
    change _ = l.work + 8#64 + 786432#64 + _
    bv_omega

abbrev Copy (c : Context) (l : Layout) (v : Input) (i : Nat) (s : Cpu) (xs : Log) (t : Cpu) :=
  Factors.Copy .stride c (digit l v i).base (target l v i).base s xs t

theorem Placed.write (h : Placed c l v u ys i s) (hi : i < (full v).size)
    (a : Copy c l v i s xs t) :
    Filled l v u ys (i+1) t ∧ index t = BitVec.ofNat 64 i ∧ t.rip = c.base + 866#64 := by
  have room := h.data.table.room
  have data : Transfer.Copied (digit l v i).base (target l v i).base 32 (byteView s.mem) (byteView t.mem) := by
    exact a.data
  have k := fixed (Factors.keep a)
  obtain ⟨out,result⟩ := Short.stride room hi h.digits h.values data
  exact ⟨⟨h.toFrame.update k.toSame out,result⟩,
    (a.index rfl).trans h.ix,a.pc⟩

#print axioms destination
#print axioms Tested.place
#print axioms Placed.write
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
