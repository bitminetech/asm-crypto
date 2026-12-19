import Proofs.KzgTrustedSetupOfBytes.Walk
import Proofs.KzgTrustedSetupOfBytes.RISCVPairTwo
import Proofs.KzgTrustedSetupOfBytes.RISCVSelect
import Proofs.KzgTrustedSetupOfBytes.RISCVResume
import Proofs.KzgTrustedSetupOfBytes.RISCVClose
import Proofs.KzgTrustedSetupOfBytes.RISCVPairOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


structure Same (a b : CPU) : Prop where
  sp : a.reg 2#5 = b.reg 2#5

structure Setup (l : Layout v) (base : Addr) (a : CPU) : Prop where
  entry : Entry l base a
  headers : Headers l a
  first : ∀ {c : Series} {i : Fin c.count} {s t : CPU}, Sized v → c.width = 48 →
    AtCall l base a s c i → Landed l base a s t c i → Nonempty (G1.ParserSite (target c base) t)
  second : ∀ {c : Series} {i : Fin c.count} {s t : CPU}, Sized v → c.width = 96 →
    AtCall l base a s c i → Landed l base a s t c i → Nonempty (G2.ParserSite (target c base) t)

inductive Journey (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | wrapper {s e t} (run : Replay base s e t) : Journey base s e t
  | first {s e t} (c : Series) (width : c.width = 48)
      (run : G1.ParseRun (target c base) s e t) : Journey base s e t
  | second {s e t} (c : Series) (width : c.width = 96)
      (run : G2.ParseRun (target c base) s e t) : Journey base s e t
  | append {s t u l r} (head : Journey base s l t) (tail : Journey base t r u) :
      Journey base s (l ++ r) u

def paired (base : Addr)  : Walk (CPU × CPU) (List Access) where
  run s e t := Journey base s.1 e t.1 ∧ Journey base s.2 e t.2
  append := fun h g => ⟨.append h.1 g.1,.append h.2 g.2⟩

def decodeBound : Nat := max (BlsG1Uncompress.RISCV64.instructionBound) (BlsG2Uncompress.RISCV64.instructionBound)

theorem AtCall.dispatch (p : Setup l base a) (q : Setup l base b) (_pub : Same a b) (h : AtCall l base a s c i) (g : AtCall l base b t c i) :
    ∃ e : List (List Access), e.length = 1 ∧ Replay base s e (landed base c s) ∧
      Replay base t e (landed base c t) := by
  have x := h.run p.entry
  have y := g.run q.entry

  rw [h.pc] at x
  rw [g.pc] at y
  exact ⟨_,rfl,x,y⟩

#print axioms AtCall.dispatch

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
