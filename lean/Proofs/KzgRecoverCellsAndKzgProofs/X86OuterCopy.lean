import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterArgs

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

open WordLoop (Site Result)
open Transfer (Fits Copied)

structure Permit (c : Context) (b : Site) (s : Cpu) : Prop where
  image : Installed c s
  rights : WordLoop.Grants c b s

variable {b : Site} {src dst : Address}

abbrev Copy (b : Site) (c : Context) (p q : Address) (s : Cpu) (xs : Log) (t : Cpu) :=
  Result b c p q s xs t

theorem Args.pair (h : Args c b src dst s) (g : Args c b src dst t)
    (a : Permit c b s) (d : Permit c b t)
    (f : Fits src dst 32) (l₁ : s.ms = none) (l₂ : t.ms = none) :
    ∃ xs m n, Copy b c src dst s xs m ∧ Copy b c src dst t xs n := by
  have left : WordLoop.At b c src dst s := ⟨h.pc,a.image,h.src,h.dst,l₁,a.rights⟩
  have right : WordLoop.At b c src dst t := ⟨g.pc,d.image,g.src,g.dst,l₂,d.rights⟩
  exact left.paired right f

theorem copied (h : Copy b c src dst s xs t) (_fit : Fits src dst 32) :
    Copied src dst 32 (byteView s.mem) (byteView t.mem) := by
  exact h.data

theorem keep (h : Copy b c src dst s xs t) :
    FactorCall.Keep s t := by
  exact h.keep

theorem Anchor.change (h : Anchor l v u ys i s) (k : FactorCall.Keep s t)
    {a : Arena.Area} (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem)) (ok : a = .short ∨ a = .factor) :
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
