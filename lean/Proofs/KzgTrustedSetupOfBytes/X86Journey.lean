import Proofs.KzgTrustedSetupOfBytes.Walk
import Proofs.KzgTrustedSetupOfBytes.X86PairTwo
import Proofs.KzgTrustedSetupOfBytes.X86Select
import Proofs.KzgTrustedSetupOfBytes.X86Resume
import Proofs.KzgTrustedSetupOfBytes.X86Close
import Proofs.KzgTrustedSetupOfBytes.X86PairOne

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (target arithmeticFamily)

structure Same (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp

structure Setup (l : Layout v) (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  entry : Entry l base fast auth a
  headers : Headers l auth

  reverse : canonical (base + 89#64) = true
  loop : ∀ c, canonical (base + BitVec.ofNat 64 (loopPC c)) = true
  callee : ∀ c, canonical (target c fast base) = true
  first : ∀ {c : Series} {i : Fin c.count} {s t : Cpu}, Sized v → c.width = 48 →
    AtCall l base a s c i → Landed l base fast a s t c i → Nonempty (G1.ParserSite fast (target c fast base) auth t)
  second : ∀ {c : Series} {i : Fin c.count} {s t : Cpu}, Sized v → c.width = 96 →
    AtCall l base a s c i → Landed l base fast a s t c i → Nonempty (G2.ParserSite fast (target c fast base) auth t)

inductive Journey (base : Val) (fast : Bool) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | wrapper {s e t} (run : LinkedReplay (profileWrapperFamily fast base) auth s e t) : Journey base fast auth s e t
  | arithmetic {s e t} (run : LinkedReplay (arithmeticFamily fast base) auth s e t) :
      Journey base fast auth s e t
  | first {s e t} (c : Series) (width : c.width = 48)
      (run : G1.ParseRun fast (target c fast base) auth s e t) : Journey base fast auth s e t
  | second {s e t} (c : Series) (width : c.width = 96)
      (run : G2.ParseRun fast (target c fast base) auth s e t) : Journey base fast auth s e t
  | append {s t u l r} (head : Journey base fast auth s l t) (tail : Journey base fast auth t r u) :
      Journey base fast auth s (l ++ r) u

def paired (base : Val) (fast : Bool) (auth : Authority) (right : Authority) : Walk (Cpu × Cpu) Event where
  run s e t := Journey base fast auth s.1 e t.1 ∧ Journey base fast right s.2 e t.2
  append := fun h g => ⟨.append h.1 g.1,.append h.2 g.2⟩

def decodeBound (fast : Bool) : Nat := max (BlsG1Uncompress.X86_64.instructionBound) (BlsG2Uncompress.X86_64.instructionBound fast)

theorem AtCall.dispatch (p : Setup l base fast auth a) (q : Setup l base fast right b) (pub : Same a b) (h : AtCall l base a s c i) (g : AtCall l base b t c i) :
    ∃ e : List Event, e.length = 1 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (landed base fast c s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (landed base fast c t) := by
  have x := h.run p.entry (p.callee c)
  have y := g.run q.entry (q.callee c)

  have st : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.progress.regs.sp,g.progress.regs.sp]
    simp only [stack,Stack.body,pub.sp]
  rw [Wrapper.callPush,h.pc,st] at x
  rw [Wrapper.callPush,g.pc] at y
  exact ⟨_,rfl,x,y⟩

#print axioms AtCall.dispatch

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
