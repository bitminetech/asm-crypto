import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterSelect
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterLead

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

open Short (source reverse)
theorem source_address (l : Layout) (v : Input) (j : Nat) :
    (source l v j).base =
      l.work + 8#64 + 1572864#64 + (BitVec.ofNat 64 (reverse j) <<< 5) := by
  change (area l v .reduced).base + BitVec.ofNat 64 (32 * reverse j) = _
  rw [Arena.base,BitVec.ofNat_mul]
  change l.work + 8#64 + 1572864#64 + _ = _
  bv_omega

theorem digit_step (l : Layout) (v : Input) (i : Nat) :
    (digit l v (i+1)).base = (digit l v i).base + 32#64 := by
  rw [← Short.address,← Short.address,BitVec.ofNat_add]
  bv_omega

structure Anchor (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (i : Nat)
    (s : CPU) : Prop extends At l v u ys i s where
  root : s.reg 19 = 1582080#64

structure Args (c : Context) (b : WordLoop.Site) (p q : Address) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (b.loop)
  src : s.reg 14 = p
  dst : s.reg 13 = q
  count : s.reg 15 = 32#64

def key (v : Input) (i : Nat) (hi : i < (absent v).size) := (absent v)[i]

attribute [local irreducible] run found

theorem Reversed.select {hi : i < (absent v).size} (h : Reversed c l v u ys i hi r xs log s) :
    let t := run .select s
    Anchor l v u ys i t ∧ Holds l v (polynomial v i) t.mem ∧
    Args c .root (source l v (key v i hi)).base (area l v .factor).base t := by
  obtain ⟨same,m,pc,reg,src,dst,count⟩ := select_effect s
  have k : Same s (run .select s) := ⟨same.1,same.2.1,same.2.2.1,same.2.2.2⟩
  have eq : (run .select s).reg 19 = 1582080#64 := by
    exact reg
  refine ⟨⟨h.post.toAt.move k m,eq⟩,by rw [m];exact h.post.digits,
    ⟨?_,?_,?_,count⟩⟩
  · rw [pc,h.reverse.pc,BitVec.add_assoc];rfl
  · rw [src,h.reverse.value,h.post.work,source_address,key]
    bv_omega
  · rw [dst,h.post.work,Arena.base];rfl

theorem Anchor.lead (h : Anchor l v u ys i s) (addr : s.pc = c.base + 504#64) :
    let t := run .lead s
    Anchor l v u ys i t ∧ t.mem = s.mem ∧
    Args c .lead (digit l v i).base (digit l v (i+1)).base t := by
  obtain ⟨same,m,pc,reg,src,dst,count⟩ := lead_effect s
  have k : Same s (run .lead s) := ⟨same.1,same.2.1,same.2.2.1,same.2.2.2⟩
  have input : (run .lead s).reg 14 = (digit l v i).base := by
    rw [src,h.iter,h.short,Short.address]
  exact ⟨⟨h.toAt.move k m,reg.trans h.root⟩,m,
    ⟨by rw [pc,addr,BitVec.add_assoc];rfl,input,
      dst.trans ((congrArg (· + 32#64) input).trans (digit_step l v i).symm),count⟩⟩

#print axioms source_address
#print axioms digit_step
#print axioms Reversed.select
#print axioms Anchor.lead
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
