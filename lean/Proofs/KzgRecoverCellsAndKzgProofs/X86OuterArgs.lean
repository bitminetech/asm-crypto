import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterSelect
import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterLead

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

structure Anchor (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (i : Nat)
    (s : Cpu) : Prop extends At l v u ys i s where
  root : s.regs.get .r12 = (area l v .factor).base

structure Args (c : Context) (b : WordLoop.Site) (p q : Address) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (WordLoop.offset b)
  src : WordLoop.src b s = p
  dst : WordLoop.dst b s = q

def key (v : Input) (i : Nat) (hi : i < (absent v).size) := (absent v)[i]

attribute [local irreducible] run found

theorem Reversed.select {hi : i < (absent v).size} (h : Reversed c l v u ys i hi r xs log s) :
    let t := run .select s
    Anchor l v u ys i t ∧ Holds l v (polynomial v i) (byteView t.mem) ∧
    Args c .root (source l v (key v i hi)).base (area l v .factor).base t := by
  obtain ⟨same,m,pc,reg,src⟩ := select_effect s h.post.live
  have k : Same s (run .select s) := ⟨same.1,same.2⟩
  have eq : (run .select s).regs.get .r12 = (area l v .factor).base := by
    rw [reg,h.post.work,Arena.base];rfl
  refine ⟨⟨h.post.toAt.move k m,eq⟩,by rw [m];exact h.post.digits,
    ⟨?_,?_,?_⟩⟩
  · rw [pc,h.reverse.pc,BitVec.add_assoc];rfl
  · unfold WordLoop.src
    simp only
    rw [src,h.reverse.value,h.post.work,source_address,key]
    bv_omega
  · exact eq

theorem Anchor.lead (h : Anchor l v u ys i s) (addr : s.rip = c.base + 586#64) :
    let t := run .lead s
    Anchor l v u ys i t ∧ t.mem = s.mem ∧
    Args c .lead (digit l v i).base (digit l v (i+1)).base t := by
  obtain ⟨same,m,pc,reg,src⟩ := lead_effect s h.live
  have k : Same s (run .lead s) := ⟨same.1,same.2⟩
  have input : (run .lead s).regs.get .rsi = (digit l v i).base := by
    rw [src,h.work,h.iter,← Short.address,Arena.base]
    change _ = l.work + 8#64 + 1576960#64 + _
    bv_omega
  exact ⟨⟨h.toAt.move k m,reg.trans h.root⟩,m,
    ⟨by rw [pc,addr,BitVec.add_assoc];rfl,input,
      ((congrArg (· + 32#64) input).trans (digit_step l v i).symm)⟩⟩

#print axioms source_address
#print axioms digit_step
#print axioms Reversed.select
#print axioms Anchor.lead
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
