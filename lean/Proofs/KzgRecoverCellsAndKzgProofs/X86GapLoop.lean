import Proofs.KzgRecoverCellsAndKzgProofs.X86GapRound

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

def End (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) :=
  Row c l v u ys 128 s ∧ s.rip = c.base + 421#64

attribute [local irreducible] cost gaps present

theorem loop {i : Nat} {s t : Cpu} (p : Supply c l v u ys) (q : Supply c l v w ys)
    (sp : u.regs.get .rsp = w.regs.get .rsp) (lt : i < 128)
    (h : Head c l v u ys i s) (g : Head c l v w ys i t) :
    ∃ xs m n, Path c s xs m ∧ Path c t xs n ∧ End c l v u ys m ∧ End c l v w ys n ∧
      xs.length ≤ (128 - i) * cost v := by
  obtain ⟨xs,m,n,a,b,⟨r,x⟩,⟨d,y⟩,le⟩ := round p q sp lt h g
  by_cases more : i+1 < 128
  · rw [if_pos more] at x y
    have left : Head c l v u ys (i+1) m := ⟨r,x⟩
    have right : Head c l v w ys (i+1) n := ⟨d,y⟩
    obtain ⟨log,e,f,p₁,p₂,h₁,h₂,len⟩ := loop p q sp more left right
    refine ⟨_,e,f,a.append p₁,b.append p₂,h₁,h₂,?_⟩
    rw [List.length_append,show 128 - i = 1 + (128 - (i+1)) by omega,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add le len
  · rw [if_neg more] at x y
    rw [show i+1 = 128 by omega] at r d
    exact ⟨xs,m,n,a,b,⟨r,x⟩,⟨d,y⟩,by rw [show 128 - i = 1 by omega,Nat.one_mul]; exact le⟩
termination_by 128 - i
decreasing_by omega

theorem End.list (h : End c l v u ys s) : Stores l v (Pipeline.absent v) (byteView s.mem) ∧
    (s.regs.get .r8).toNat = (Pipeline.absent v).size := by
  rw [← Pipeline.gapsDone]
  exact ⟨h.1.stored,h.1.length⟩

attribute [local irreducible] move

theorem Supply.paired (p : Supply c l v u ys) (q : Supply c l v w ys)
    (sp : u.regs.get .rsp = w.regs.get .rsp) (h : Start c l v u ys s) (g : Start c l v w ys t) :
    ∃ xs m n, Path c s xs m ∧ Path c t xs n ∧ End c l v u ys m ∧ End c l v w ys n ∧
      xs.length ≤ 4 + 128 * cost v := by
  have one := blockPath .init s h.pc h.image (p.init _ h)
  have two := blockPath .init t g.pc g.image (q.init _ g)
  have same := (start_trace s t h.live g.live (h.pc.trans g.pc.symm)).1
  rw [← same] at two
  obtain ⟨xs,m,n,r,d,x,y,len⟩ := Scan.loop p q sp (i := 0) (by decide) h.beginLoop g.beginLoop
  refine ⟨_,m,n,one.append r,two.append d,x,y,?_⟩
  rw [List.length_append]
  exact Nat.add_le_add (lengths .init s) len

#print axioms loop
#print axioms End.list
#print axioms Supply.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
