import Proofs.KzgVerifyImpl.X86ScalarMulPResult
import Proofs.KzgVerifyImpl.X86ADXMulPResult
import Proofs.KzgVerifyImpl.X86ScalarAddPResult
import Proofs.KzgVerifyImpl.X86ADXAddPResult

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


def MulPGrant (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop :=
  if fast then ADX.MulPSite (ADX.mulPBase base) auth s else Scalar.MulPSite (Scalar.mulPBase base) auth s

def MulPPath (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop :=
  if fast then LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (ADX.mulPBase base)) auth s e t
  else LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.family (Scalar.mulPBase base)) auth s e t

def mulPCost (fast : Bool) : Nat :=
  if fast then Crypto.Kzg.G1Fft.X86_64.Session.MultiplyADX.cost
  else Crypto.Kzg.G1Fft.X86_64.Session.Multiply.cost

theorem mulP_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b)
    (h : Launched l arg fast base a s .mulP) (j : Launched l arg fast base b t .mulP)
    (g : MulPGrant fast base auth s) (k : MulPGrant fast base auth t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, List.length e ≤ mulPCost fast ∧
      MulPPath fast base auth s e u ∧ MulPPath fast base auth t e v ∧
      At l arg base a u .mulP ∧ At l arg base b v .mulP := by
  cases fast
  · exact Scalar.mulP_pair p q h j g k same
  · exact ADX.mulP_pair p q h j g k same

def AddPGrant (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop :=
  if fast then ADX.AddPSite (ADX.addPBase base) auth s else Scalar.AddPSite (Scalar.addPBase base) auth s

def AddPPath (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop :=
  if fast then LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.ADX.family (ADX.addPBase base)) auth s e t
  else LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.family (Scalar.addPBase base)) auth s e t

def addPCost (fast : Bool) : Nat :=
  if fast then Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.cost
  else Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.cost

theorem addP_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b)
    (h : Launched l arg fast base a s .addP) (j : Launched l arg fast base b t .addP)
    (g : AddPGrant fast base auth s) (k : AddPGrant fast base auth t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, List.length e ≤ addPCost fast ∧
      AddPPath fast base auth s e u ∧ AddPPath fast base auth t e v ∧
      At l arg base a u .addP ∧ At l arg base b v .addP := by
  cases fast
  · exact Scalar.addP_pair p q h j g k same
  · exact ADX.addP_pair p q h j g k same

#print axioms mulP_pair
#print axioms addP_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
