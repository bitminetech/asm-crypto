import Proofs.KzgVerifyImpl.ARMNegResult
import Proofs.KzgVerifyImpl.ARMCanonResult
import Proofs.KzgVerifyImpl.ARMFlipResult
import Proofs.KzgVerifyImpl.ARMMulQResult
import Proofs.KzgVerifyImpl.ARMAddQResult
import Proofs.KzgVerifyImpl.ARMPairResult
import Proofs.KzgVerifyImpl.ARMMulPResult
import Proofs.KzgVerifyImpl.ARMAddPResult

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}


structure Setup (l : Layout) (arg : Input) (base : Address) (a : State) : Prop where
  entry : Entry l arg base a
  materials : Materials l base a
  pad : PadRights l a
  negY : ∀ {s}, Launched l arg base a s .negY → NegSite (negBase base) s
  canonY : ∀ {s}, Launched l arg base a s .canonY → CanonSite (canonBase base) s
  mulP : ∀ {s}, Launched l arg base a s .mulP → MulPSite (mulPBase base) s
  addP : ∀ {s}, Launched l arg base a s .addP → AddPSite (addPBase base) s
  negH : ∀ {s}, Launched l arg base a s .negH → FlipSite (flipBase base) s
  negZ : ∀ {s}, Launched l arg base a s .negZ → NegSite (negBase base) s
  canonZ : ∀ {s}, Launched l arg base a s .canonZ → CanonSite (canonBase base) s
  mulQ : ∀ {s}, Launched l arg base a s .mulQ → MulQSite (mulQBase base) s
  addQ : ∀ {s}, Launched l arg base a s .addQ → AddQSite (addQBase base) s
  pairing : ∀ {s}, Launched l arg base a s .pairing → PairSite l (stack a) s

structure Same (a b : State) : Prop where
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr

inductive Journey (base : Address) : State → List InstructionObservation → State → Prop where
  | wrapper {s t e} (run : LinkedExecution (imageAt base) s e t) :
      Journey base s e t
  | neg {s t e} (done : t = negRun s)
      (run : NegPath base s e t) :
      Journey base s e t
  | canon {s t e} {v : Crypto.Kzg.FrCanonical.ARM64.Invocation (canonBase base)}
      (cpu : v.cpu = s)
      (run : Crypto.Kzg.G1Fft.ARM64.Session.Canonical.Route v e t) :
      Journey base s e t
  | mulP {s t e}
      (run : Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution (mulPBase base) s e t) :
      Journey base s e t
  | addP {s t e}
      (run : Crypto.BlsG1Add.Standard.ARM64.FamilyPath (addPBase base) s e t) :
      Journey base s e t
  | flip {s t e} (kept : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s t)
      (run : FlipPath base s e t) :
      Journey base s e t
  | mulQ {s t e} (kept : Crypto.BlsG2Neg.ARM64.samePlatform s t)
      (run : Crypto.BlsG2Mul.ARM64.LinkedExecution (mulQBase base) s e t) :
      Journey base s e t
  | addQ {s t e} (kept : Crypto.ARM64.Imported.ModeledCPUABI s t)
      (run : Crypto.BlsG2Add.ARM64.LinkedExecution (addQBase base) s e t) :
      Journey base s e t
  | pairing {s t e} {xs : List Crypto.BlsPairingCheck.Pair} (pos : s.pc = base + BitVec.ofInt 64 CallSite.pairing.delta)
      (run : Crypto.BlsPairingCheck.ARM64.Path s.pc s e t)
      (out : Crypto.BlsPairingCheck.ARM64.Outcome s t xs) :
      Journey base s e t
  | append {s u t e f} (left : Journey base s e u) (right : Journey base u f t) :
      Journey base s (e ++ f) t

def Station (l : Layout) (arg : Input) (base : Address) (a : State) (i : Option Phase) (s : State) : Prop :=
  match i with
  | some ph => At l arg base a s ph
  | none => AtExit l arg base a s

def Step (l : Layout) (arg : Input) (base : Address) (a b : State)
    (i j : Option Phase) (budget : Nat) : Prop :=
  ∀ {s t}, Station l arg base a i s → Station l arg base b i t →
    ∃ e u v, List.length e ≤ budget ∧ Journey base s e u ∧ Journey base t e v ∧
      Station l arg base a j u ∧ Station l arg base b j v

theorem Step.compose {i j k : Option Phase} {m n : Nat}
    (x : Step l arg base a b i j m) (y : Step l arg base a b j k n) :
    Step l arg base a b i k (m+n) := by
  intro s t h r
  obtain ⟨e,u,v,len,p,q,f,g⟩ := x h r
  obtain ⟨z,a',b',len',p',q',f',g'⟩ := y f g
  exact ⟨e ++ z,a',b',by rw [List.length_append];exact Nat.add_le_add len len',
    .append p p',.append q q',f',g'⟩

#print axioms Setup
#print axioms Journey

#print axioms Step.compose

end Crypto.Kzg.VerifyImpl.ARM64.Stages
