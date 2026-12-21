import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapRecord

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : CPU} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

attribute [local irreducible] move gaps present

def Step (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (i : Nat) (s : CPU) :=
  Row c l v u ys (i+1) s ∧ s.pc = c.base + (if i+1 < 128 then 332#64 else 378#64)

def cost (v : Input) := 12 * v.indices.length + 16

theorem round (p : Supply c l v u ys) (q : Supply c l v w ys)
    (sp : u.reg 2 = w.reg 2) (lt : i < 128)
    (h : Head c l v u ys i s) (g : Head c l v w ys i t) :
    ∃ xs m n, Path c s xs m ∧ Path c t xs n ∧ Step c l v u ys i m ∧ Step c l v w ys i n ∧
      xs.length ≤ cost v := by
  have same := (start_trace s t (h.2.trans g.2.symm)).2
  have first := blockPath .reset s h.2 h.1.image (p.reset _ _ h lt)
  have second := blockPath .reset t g.2 g.1.image (q.reset _ _ g lt)
  rw [← same] at second
  obtain ⟨h₁,a⟩ := restart h
  obtain ⟨g₁,b⟩ := restart g
  obtain ⟨scan,m,n,l₁,r₁,hs,gs,len⟩ :=
    search p.toRights q.toRights sp lt (Nat.zero_le _) h₁ g₁ a b
  obtain ⟨stored,d,e,l₂,r₂,left,right,sz⟩ := record p q lt hs gs
  have eq : blockLog .next d = blockLog .next e :=
    advance_trace d e (left.pc.trans right.pc.symm)
  have l₃ := blockPath .next d left.pc left.image (p.advance _ _ left lt)
  have r₃ := blockPath .next e right.pc right.image (q.advance _ _ right lt)
  rw [← eq] at r₃
  refine ⟨_,_,_,((first.append l₁).append l₂).append l₃,
    ((second.append r₁).append r₂).append r₃,left.advance lt,right.advance lt,?_⟩
  have small := lengths .reset s
  have last := lengths .next d
  simp only [List.length_append,cost]
  omega

#print axioms round
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
