import Proofs.KzgTrustedSetupOfBytes.Walk
import Proofs.KzgTrustedSetupOfBytes.ARMPairTwo
import Proofs.KzgTrustedSetupOfBytes.ARMSelect
import Proofs.KzgTrustedSetupOfBytes.ARMResume
import Proofs.KzgTrustedSetupOfBytes.ARMClose
import Proofs.KzgTrustedSetupOfBytes.ARMPairOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


structure Same (a b : State) : Prop where
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr

structure Setup (l : Layout v) (base : Address) (fast : Bool) (a : State) : Prop where
  entry : Entry l base a
  headers : Headers l a
  first : ∀ {c : Series} {i : Fin c.count} {s t : State}, Sized v → c.width = 48 →
    AtCall l base fast a s c i → Landed l base fast a s t c i → Nonempty (G1.ParserSite (target c base) t)
  second : ∀ {c : Series} {i : Fin c.count} {s t : State}, Sized v → c.width = 96 →
    AtCall l base fast a s c i → Landed l base fast a s t c i → Nonempty (G2.ParserSite (target c base) t)

inductive Journey (base : Address) : State → List InstructionObservation → State → Prop where
  | wrapper {s e t} (run : LinkedExecution (imageAt base) s e t) : Journey base s e t
  | first {s e t} (c : Series) (width : c.width = 48)
      (run : G1.ParseRun (target c base) s e t) : Journey base s e t
  | second {s e t} (c : Series) (width : c.width = 96)
      (run : G2.ParseRun (target c base) s e t) : Journey base s e t
  | append {s t u l r} (head : Journey base s l t) (tail : Journey base t r u) :
      Journey base s (l ++ r) u

def paired (base : Address)  : Walk (State × State) InstructionObservation where
  run s e t := Journey base s.1 e t.1 ∧ Journey base s.2 e t.2
  append := fun h g => ⟨.append h.1 g.1,.append h.2 g.2⟩

def decodeBound : Nat := max (BlsG1Uncompress.ARM64.pairedBound) (BlsG2Uncompress.ARM64.pairedBound)

theorem AtCall.dispatch (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) (h : AtCall l base fast a s c i) (g : AtCall l base fast b t c i) :
    ∃ e : List InstructionObservation, e.length = 1 ∧ LinkedExecution (imageAt base) s e (landed base c s) ∧
      LinkedExecution (imageAt base) t e (landed base c t) := by
  have x := h.run p.entry
  have y := g.run q.entry

  have sp : s.sp = t.sp := by
    rw [h.progress.regs.sp,g.progress.regs.sp]
    simp only [stack,Stack.body,pub.sp]
  rw [← sp] at y
  exact ⟨_,rfl,x,y⟩

#print axioms AtCall.dispatch

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
