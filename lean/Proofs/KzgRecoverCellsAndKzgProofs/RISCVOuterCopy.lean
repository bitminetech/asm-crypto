import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterArgs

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

open WordLoop (Site Result)
open Transfer (Fits Copied)

structure Permit (c : Context) (b : Site) (s : CPU) : Prop where
  image : Installed c s
  rights : WordLoop.supply c 4 s

variable {b : Site} {src dst : Address}

abbrev Copy (b : Site) (c : Context) (p q : Address) (s : CPU) (xs : Log) (t : CPU) :=
  Result b c p q 4 s xs t

theorem Args.pair (h : Args c b src dst s) (g : Args c b src dst t)
    (a : Permit c b s) (d : Permit c b t) :
    ∃ xs m n, Copy b c src dst s xs m ∧ Copy b c src dst t xs n := by
  have left : WordLoop.Cursor b c src dst 4 s :=
    ⟨h.pc,a.image,h.src,h.dst,by rw [h.count];rfl⟩
  have right : WordLoop.Cursor b c src dst 4 t :=
    ⟨g.pc,d.image,g.src,g.dst,by rw [g.count];rfl⟩
  exact left.paired right a.rights d.rights

theorem copied (h : Copy b c src dst s xs t) (fit : Fits src dst 32) :
    Copied src dst 32 s.mem t.mem := by
  rw [h.data]
  exact Transfer.moved (n := 4) fit _

theorem keep (h : Copy b c src dst s xs t) :
    FactorCall.Keep s t := by
  obtain ⟨a,d,e,f,g,i,j,k,n⟩ := h.keep
  exact ⟨a,d,e,f,g,i,j,k,n,h.index.1,h.index.2.1,h.index.2.2.1,h.index.2.2.2⟩

theorem Anchor.change (h : Anchor l v u ys i s) (k : FactorCall.Keep s t)
    {a : Arena.Area} (f : Impact l v (stack u) a s.mem t.mem) (ok : a = .short ∨ a = .factor) :
    Anchor l v u ys i t :=
  ⟨h.toAt.change (fixed k) f ok,k.2.2.2.1.trans h.root⟩

theorem Anchor.move (h : Anchor l v u ys i s) (k : FactorCall.Keep s t) (m : t.mem = s.mem) :
    Anchor l v u ys i t :=
  ⟨h.toAt.move (fixed k) m,k.2.2.2.1.trans h.root⟩

#print axioms Args.pair
#print axioms copied
#print axioms keep
#print axioms Anchor.change
#print axioms Anchor.move
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
