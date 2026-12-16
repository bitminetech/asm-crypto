import Proofs.KzgQuotientInDomain.RISCVReturned

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.AES128CTR.RISCV64 (observations observations_length)

structure Agreement (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  left : s.reg 10#5 = t.reg 10#5
  right : s.reg 11#5 = t.reg 11#5
  dest : s.reg 12#5 = t.reg 12#5
  link : s.reg 1#5 = t.reg 1#5

namespace Add
open Crypto.Kzg.FrAdd.RISCV64

def cost : Nat := code.length

theorem raw {l r : Address} (a : Invocation (receiver l .add)) (b : Invocation (receiver r .add))
    (base : l = r)
    (codeA : Loaded (images l) a.cpu.mem) (codeB : Loaded (images r) b.cpu.mem)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (List Access), es.length = cost ∧
      Replay (images l) a.cpu es (Crypto.P256.ModAdd.RISCV64.execute code a.cpu) ∧
      Replay (images r) b.cpu es (Crypto.P256.ModAdd.RISCV64.execute code b.cpu) := by
  subst r
  obtain ⟨execA,grantsA⟩ := Crypto.Kzg.FrAdd.RISCV64.Quotient.access a
  obtain ⟨execB,grantsB⟩ := Crypto.Kzg.FrAdd.RISCV64.Quotient.access b
  have p := embed_core (add_checked l) codeA a.pc execA grantsA
  have q := embed_core (add_checked l) codeB b.pc execB grantsB
  have eq := public_trace (s := a.cpu) (t := b.cpu)
    ⟨a.pc.trans b.pc.symm,same.left,same.right,same.dest,same.link,same.stack⟩
  rw [← eq] at q
  exact ⟨_,observations_length _ _,p,q⟩

end Add

namespace Sub
open Crypto.Kzg.FrSub.RISCV64

def cost : Nat := code.length

theorem raw {l r : Address} (a : Invocation (receiver l .sub)) (b : Invocation (receiver r .sub))
    (base : l = r)
    (codeA : Loaded (images l) a.cpu.mem) (codeB : Loaded (images r) b.cpu.mem)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (List Access), es.length = cost ∧
      Replay (images l) a.cpu es (Crypto.P256.ModAdd.RISCV64.execute code a.cpu) ∧
      Replay (images r) b.cpu es (Crypto.P256.ModAdd.RISCV64.execute code b.cpu) := by
  subst r
  obtain ⟨execA,grantsA⟩ := Crypto.Kzg.FrSub.RISCV64.Quotient.access a
  obtain ⟨execB,grantsB⟩ := Crypto.Kzg.FrSub.RISCV64.Quotient.access b
  have p := embed_core (sub_checked l) codeA a.pc execA grantsA
  have q := embed_core (sub_checked l) codeB b.pc execB grantsB
  have eq := public_trace (s := a.cpu) (t := b.cpu)
    ⟨a.pc.trans b.pc.symm,same.left,same.right,same.dest,same.link,same.stack⟩
  rw [← eq] at q
  exact ⟨_,observations_length _ _,p,q⟩

end Sub

namespace Multiply
open Crypto.Kzg.FrMul.RISCV64

def cost : Nat := program.length

theorem raw {l r : Address} (a : Invocation (receiver l .mul)) (b : Invocation (receiver r .mul))
    (base : l = r)
    (codeA : Loaded (images l) a.cpu.mem) (codeB : Loaded (images r) b.cpu.mem)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (List Access), es.length = cost ∧
      Replay (images l) a.cpu es (Crypto.Poly1305.RISCV64.execute program a.cpu) ∧
      Replay (images r) b.cpu es (Crypto.Poly1305.RISCV64.execute program b.cpu) := by
  subst r
  revert same
  revert codeA codeB
  revert a b
  rw [← mul_base]
  intro a b codeA codeB same
  have agree : Crypto.Poly1305.RISCV64.PublicFlow Crypto.Kzg.FrMul.RISCV64.initialRegisters a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm,?_⟩
    intro reg hit
    simp only [initialRegisters,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · exact same.link
    · exact same.stack
    · exact same.left
    · exact same.right
    · exact same.dest
  obtain ⟨es,len,p,q⟩ := BatchInverse.RISCV64.Multiply.paired (base := batch l) a b
    ⟨fun i => codeA.bytes (.child i),fun i => codeA.readOnly (.child i)⟩
    ⟨fun i => codeB.bytes (.child i),fun i => codeB.readOnly (.child i)⟩ agree
  exact ⟨_,len,embed_batch p,embed_batch q⟩

end Multiply

end Crypto.Kzg.QuotientInDomain.RISCV64
