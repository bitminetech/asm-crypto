import Proofs.KzgVerifyBlobKzgProofBatch.X86AdditionPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Fft (HasPoint)
open EthLib.Cryptography.Bls (G1)
open Differences (tmp)
open Addition (Inputs)

namespace GeneratorMul

def limit (ctx : Context) := if ctx.adx then Crypto.Kzg.G1Fft.X86_64.Session.MultiplyADX.cost else Crypto.Kzg.G1Fft.X86_64.Session.Multiply.cost
def Site (ctx : Context) (r : Region) (s : Cpu) :=
  if ctx.adx then ADX.Site ctx r s else Scalar.Site ctx r s

def Path (ctx : Context) (s : Cpu) (e : Events) (t : Cpu) :=
  if ctx.adx then ADX.Path ctx s e t else Scalar.Path ctx s e t

variable {ctx : Context} {r : Region} {n i cap : Nat} {p : Bool} {s t : Cpu}
    {u v u' v' : Point}

theorem Site.pair (h : Site ctx r s) (j : Site ctx r t) (ready : Ready r cap n)
    (sp : PointArgs.sp s = PointArgs.sp t)
    (gen : HasPoint (byteView s.mem) (tmp r) G1.generator)
    (gen' : HasPoint (byteView t.mem) (tmp r) G1.generator) :
    ∃ e u v, List.length e ≤ limit ctx ∧
      Path ctx s e u ∧ Path ctx t e v ∧ Effect ctx r s u ∧ Effect ctx r t v := by
  unfold Site at h j
  unfold Path limit
  by_cases fast : ctx.adx = true
  · simp only [if_pos fast] at h j ⊢
    exact ADX.Site.pair h j ready sp gen gen'
  · simp only [if_neg fast] at h j ⊢
    exact Scalar.Site.pair h j ready sp gen gen'

#print axioms Site.pair
end GeneratorMul

namespace PointAdd

def limit (ctx : Context) := if ctx.adx then Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.cost else Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.cost
def Site (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : Cpu) :=
  if ctx.adx then ADX.Site ctx r n i p s else Scalar.Site ctx r n i p s

def Path (ctx : Context) (p : Bool) (s : Cpu) (e : Events) (t : Cpu) :=
  if ctx.adx then ADX.Path ctx p s e t else Scalar.Path ctx p s e t

variable {ctx : Context} {r : Region} {n i cap : Nat} {p : Bool} {s t : Cpu}
    {u v u' v' : Point}

theorem Site.pair (h : Site ctx r n i p s) (j : Site ctx r n i p t) (ready : Ready r cap n)
    (sp : PointArgs.sp s = PointArgs.sp t)
    (l : Inputs r n i p (byteView s.mem) u v) (r' : Inputs r n i p (byteView t.mem) u' v') :
    ∃ e a b, List.length e ≤ limit ctx ∧
      Path ctx p s e a ∧ Path ctx p t e b ∧ Effect ctx r n i p s a ∧ Effect ctx r n i p t b := by
  unfold Site at h j
  unfold Path limit
  by_cases fast : ctx.adx = true
  · simp only [if_pos fast] at h j ⊢
    exact ADX.Site.pair h j ready sp l r'
  · simp only [if_neg fast] at h j ⊢
    exact Scalar.Site.pair h j ready sp l r'

#print axioms Site.pair
end PointAdd
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
