import Proofs.KzgVerifyImpl.X86NegResult
import Proofs.KzgVerifyImpl.X86CanonResult
import Proofs.KzgVerifyImpl.X86FlipResult
import Proofs.KzgVerifyImpl.X86MulQResult
import Proofs.KzgVerifyImpl.X86AddQResult
import Proofs.KzgVerifyImpl.X86PairResult
import Proofs.KzgVerifyImpl.X86Profiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

structure Setup (l : Layout) (arg : Input) (base : Val) (auth : Authority) (a : Cpu) : Prop where
  entry : Entry l arg base hasADX auth a
  materials : Materials l base auth a
  pad : PadRights l auth
  negY : ∀ {s}, Launched l arg hasADX base a s .negY → NegSite (negBase hasADX base) auth s
  canonY : ∀ {s}, Launched l arg hasADX base a s .canonY → CanonSite (canonBase hasADX base) auth s
  mulP : ∀ {s}, Launched l arg hasADX base a s .mulP → MulPGrant hasADX base auth s
  addP : ∀ {s}, Launched l arg hasADX base a s .addP → AddPGrant hasADX base auth s
  negH : ∀ {s}, Launched l arg hasADX base a s .negH → FlipSite auth s
  negZ : ∀ {s}, Launched l arg hasADX base a s .negZ → NegSite (negBase hasADX base) auth s
  canonZ : ∀ {s}, Launched l arg hasADX base a s .canonZ → CanonSite (canonBase hasADX base) auth s
  mulQ : ∀ {s}, Launched l arg hasADX base a s .mulQ → MulQSite (mulQBase hasADX base) auth s
  addQ : ∀ {s}, Launched l arg hasADX base a s .addQ → AddQSite (addQBase hasADX base) auth s
  pairing : ∀ {s}, Launched l arg hasADX base a s .pairing → PairSite l (stack a) auth s

structure Same (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp

inductive Journey (base : Val) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | wrapper {s t e} (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) :
      Journey base auth s e t
  | neg {s t e}
      (run : NegPath hasADX base auth s e t) :
      Journey base auth s e t
  | canon {s t e} {v : Crypto.Kzg.FrCanonical.X86_64.Invocation (canonBase hasADX base)}
      (cpu : v.cpu = s) (allowed : v.authority = auth)
      (run : Crypto.Kzg.G1Fft.X86_64.Session.Canonical.Route v e t) :
      Journey base auth s e t
  | mulP {s t e}
      (run : MulPPath hasADX base auth s e t) :
      Journey base auth s e t
  | addP {s t e}
      (run : AddPPath hasADX base auth s e t) :
      Journey base auth s e t
  | flip {s t e}
      (run : LinkedReplay (Crypto.BlsG2Uncompress.X86_64.negFamily (flipBase hasADX base)) auth s e t) :
      Journey base auth s e t
  | mulQ {s t e}
      (run : MulQPath base auth s e t) :
      Journey base auth s e t
  | addQ {s t e} (pos : s.rip = CallSite.addQ.target hasADX base)
      (run : Crypto.BlsG2Add.X86_64.Path s auth s e t) :
      Journey base auth s e t
  | pairing {s t e} {xs : List Crypto.BlsPairingCheck.Pair} (pos : s.rip = CallSite.pairing.target hasADX base)
      (run : Crypto.BlsPairingCheck.X86_64.Path s auth s e t)
      (out : Crypto.BlsPairingCheck.X86_64.Outcome s t xs) :
      Journey base auth s e t
  | append {s u t e f} (left : Journey base auth s e u) (right : Journey base auth u f t) :
      Journey base auth s (e ++ f) t

def Station (l : Layout) (arg : Input) (base : Val) (a : Cpu) (i : Option Phase) (s : Cpu) : Prop :=
  match i with
  | some ph => At l arg base a s ph
  | none => AtExit l arg base a s

def Step (l : Layout) (arg : Input) (base : Val) (auth : Authority) (a b : Cpu)
    (i j : Option Phase) (budget : Nat) : Prop :=
  ∀ {s t}, Station l arg base a i s → Station l arg base b i t →
    ∃ e u v, List.length e ≤ budget ∧ Journey base auth s e u ∧ Journey base auth t e v ∧
      Station l arg base a j u ∧ Station l arg base b j v

theorem Step.compose {i j k : Option Phase} {m n : Nat}
    (x : Step l arg base auth a b i j m) (y : Step l arg base auth a b j k n) :
    Step l arg base auth a b i k (m+n) := by
  intro s t h r
  obtain ⟨e,u,v,len,p,q,f,g⟩ := x h r
  obtain ⟨z,a',b',len',p',q',f',g'⟩ := y f g
  exact ⟨e ++ z,a',b',by rw [List.length_append];exact Nat.add_le_add len len',
    .append p p',.append q q',f',g'⟩

#print axioms Setup
#print axioms Journey

#print axioms Step.compose

end Crypto.Kzg.VerifyImpl.X86_64.Stages
