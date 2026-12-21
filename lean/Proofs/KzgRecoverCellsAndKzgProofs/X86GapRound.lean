import Proofs.KzgRecoverCellsAndKzgProofs.X86GapRecord

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

attribute [local irreducible] move gaps present

def Step (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (i : Nat) (s : Cpu) :=
  Row c l v u ys (i+1) s ∧ s.rip = c.base + (if i+1 < 128 then 375#64 else 421#64)

def cost (v : Input) := 12 * v.indices.length + 16

theorem round (p : Supply c l v u ys) (q : Supply c l v w ys)
    (sp : u.regs.get .rsp = w.regs.get .rsp) (lt : i < 128)
    (h : Head c l v u ys i s) (g : Head c l v w ys i t) :
    ∃ xs m n, Path c s xs m ∧ Path c t xs n ∧ Step c l v u ys i m ∧ Step c l v w ys i n ∧
      xs.length ≤ cost v := by
  have same := (start_trace s t h.1.live g.1.live (h.2.trans g.2.symm)).2
  have first := blockPath .reset s h.2 h.1.image (p.reset _ _ h lt)
  have second := blockPath .reset t g.2 g.1.image (q.reset _ _ g lt)
  rw [← same] at second
  obtain ⟨h₁,a⟩ := restart h
  obtain ⟨g₁,b⟩ := restart g
  obtain ⟨scan,m,n,l₁,r₁,hs,gs,len⟩ :=
    search p.toRights q.toRights sp lt (Nat.zero_le _) h₁ g₁ a b
  obtain ⟨stored,d,e,l₂,r₂,left,right,sz⟩ := record p q lt hs gs
  have eq : blockLog .next d = blockLog .next e :=
    advance_trace d e left.live right.live (left.pc.trans right.pc.symm)
  have l₃ := blockPath .next d left.pc left.image (p.advance _ _ left lt)
  have r₃ := blockPath .next e right.pc right.image (q.advance _ _ right lt)
  rw [← eq] at r₃
  refine ⟨_,_,_,((first.append l₁).append l₂).append l₃,
    ((second.append r₁).append r₂).append r₃,left.advance lt p.outer,right.advance lt q.outer,?_⟩
  have small := lengths .reset s
  have last := lengths .next d
  simp only [List.length_append,cost]
  omega

#print axioms round
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
