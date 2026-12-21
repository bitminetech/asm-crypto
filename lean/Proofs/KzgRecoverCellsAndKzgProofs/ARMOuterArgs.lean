import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterSelect
import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterLead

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

structure Anchor (l : Layout) (v : Input) (u : State) (ys : List CosetEvals) (i : Nat)
    (s : State) : Prop extends At l v u ys i s where
  root : s.readReg64 .x21 = (area l v .factor).base

structure Args (c : Context) (b : WordLoop.Site) (p q : Address) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (WordLoop.offset b)
  src : WordLoop.src b s = p
  dst : WordLoop.dst b s = q

def key (v : Input) (i : Nat) (hi : i < (absent v).size) := (absent v)[i]

attribute [local irreducible] run found

theorem Reversed.select {hi : i < (absent v).size} (h : Reversed c l v u ys i hi r xs log s) :
    let t := run .select s
    Anchor l v u ys i t ∧ Holds l v (polynomial v i) t.mem ∧
    Args c .root (source l v (key v i hi)).base (area l v .factor).base t := by
  obtain ⟨same,m,pc,reg,src,dst⟩ := select_effect s
  have k : Same s (run .select s) := ⟨same.1,same.2.1,same.2.2.1,same.2.2.2⟩
  have eq : (run .select s).readReg64 .x21 = (area l v .factor).base := by
    rw [reg,h.post.work,Arena.base];rfl
  refine ⟨⟨h.post.toAt.move k m,eq⟩,by rw [m];exact h.post.digits,
    ⟨?_,?_,?_⟩⟩
  · rw [pc,h.reverse.pc,BitVec.add_assoc];rfl
  · unfold WordLoop.src
    simp only
    rw [src,h.reverse.value,h.post.work,source_address,key]
  · exact dst.trans (reg.symm.trans eq)

theorem Anchor.lead (h : Anchor l v u ys i s) (addr : s.pc = c.base + 524#64) :
    let t := run .lead s
    Anchor l v u ys i t ∧ t.mem = s.mem ∧
    Args c .lead (digit l v i).base (digit l v (i+1)).base t := by
  obtain ⟨same,m,pc,reg,src,dst⟩ := lead_effect s
  have k : Same s (run .lead s) := ⟨same.1,same.2.1,same.2.2.1,same.2.2.2⟩
  have input : (run .lead s).readReg64 .x11 = (digit l v i).base := by
    have ix : s.readReg64 .x26 = BitVec.ofNat 64 i := h.iter
    rw [src,h.short,ix,Short.address]
  exact ⟨⟨h.toAt.move k m,reg.trans h.root⟩,m,
    ⟨by rw [pc,addr,BitVec.add_assoc];rfl,input,
      dst.trans ((congrArg (· + 32#64) input).trans (digit_step l v i).symm)⟩⟩

#print axioms source_address
#print axioms digit_step
#print axioms Reversed.select
#print axioms Anchor.lead
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
