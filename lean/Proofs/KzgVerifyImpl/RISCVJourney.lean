import Proofs.KzgVerifyImpl.RISCVNegResult
import Proofs.KzgVerifyImpl.RISCVCanonResult
import Proofs.KzgVerifyImpl.RISCVFlipResult
import Proofs.KzgVerifyImpl.RISCVMulQResult
import Proofs.KzgVerifyImpl.RISCVAddQResult
import Proofs.KzgVerifyImpl.RISCVPairResult
import Proofs.KzgVerifyImpl.RISCVMulPResult
import Proofs.KzgVerifyImpl.RISCVAddPResult

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents Observation)
variable {sc : BorrowScope}

structure Setup (l : Layout) (arg : Input) (base : Addr) (sc : BorrowScope) (a : CPU) : Prop where
  entry : Entry l arg base a
  materials : Materials l base a
  pad : PadRights l a
  negY : ∀ {s}, Launched l arg base a s .negY → NegSite (negBase base) s
  canonY : ∀ {s}, Launched l arg base a s .canonY → CanonSite (canonBase base) s
  mulP : ∀ {s}, Launched l arg base a s .mulP → MulPSite s
  addP : ∀ {s}, Launched l arg base a s .addP → AddPSite s
  negH : ∀ {s}, Launched l arg base a s .negH → FlipSite s
  negZ : ∀ {s}, Launched l arg base a s .negZ → NegSite (negBase base) s
  canonZ : ∀ {s}, Launched l arg base a s .canonZ → CanonSite (canonBase base) s
  mulQ : ∀ {s}, Launched l arg base a s .mulQ → MulQSite s
  addQ : ∀ {s}, Launched l arg base a s .addQ → AddQPlaced base s
  pairing : ∀ {s}, Launched l arg base a s .pairing → PairSite l (stack a) sc s

structure Same (a b : CPU) : Prop where
  sp : a.reg 2#5 = b.reg 2#5

inductive Journey (base : Addr) (sc : BorrowScope) : CPU → List (List Observation) → CPU → Prop where
  | wrapper {s t e} (code : CodeLoadedAt base s) (run : Replay base s e t) :
      Journey base sc s (nativeEvents e) t
  | neg {s t e} (code : NegSite (negBase base) s) (done : t = negRun s)
      (run : NegPath base s e t) :
      Journey base sc s (nativeEvents e) t
  | canon {s t e} {v : Crypto.Kzg.FrCanonical.RISCV64.Invocation (canonBase base)}
      (cpu : v.cpu = s)
      (run : Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.Route v e t) :
      Journey base sc s (nativeEvents e) t
  | mulP {s t e} (site : Crypto.BlsG1Mul.Standard.RISCV64.ImageGrants s s) (code : Crypto.RISCV64.Linked.Loaded (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s.mem) (pos : s.pc = base + BitVec.ofInt 64 CallSite.mulP.delta)
      (run : Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s e t) :
      Journey base sc s (nativeEvents e) t
  | addP {s t e} (code : Crypto.BlsG1Add.Standard.RISCV64.Placed s s) (pos : s.pc = base + BitVec.ofInt 64 CallSite.addP.delta)
      (run : Crypto.BlsG1Add.Standard.RISCV64.Path s s e t) :
      Journey base sc s (nativeEvents e) t
  | flip {s t e} (code : Crypto.BlsFp2NegStandard.RISCV64.Placed s s) (kept : Crypto.BlsG2Uncompress.RISCV64.Fixed s t) (pos : s.pc = base + BitVec.ofInt 64 CallSite.negH.delta)
      (run : Crypto.BlsFp2NegStandard.RISCV64.Path s s e t) :
      Journey base sc s (nativeEvents e) t
  | mulQ {s t e} (site : Crypto.BlsG2Mul.Standard.RISCV64.Placed s s) (code : Crypto.RISCV64.Linked.Loaded (Crypto.BlsG2Mul.Standard.RISCV64.linkedAt s) s.mem) (pos : s.pc = base + BitVec.ofInt 64 CallSite.mulQ.delta)
      (run : Crypto.RISCV64.Linked.Replay (Crypto.BlsG2Mul.Standard.RISCV64.linkedAt s) s e t) :
      Journey base sc s (nativeEvents e) t
  | addQ {s t e} (pos : s.pc = base + BitVec.ofInt 64 CallSite.addQ.delta)
      (run : AddQPath base s e t) :
      Journey base sc s (nativeEvents e) t
  | pairing {s t e} {xs : List Crypto.BlsPairingCheck.Pair} (pos : s.pc = base + BitVec.ofInt 64 CallSite.pairing.delta)
      (run : Crypto.BlsPairingCheck.RISCV64.Path s sc s e t)
      (out : Crypto.BlsPairingCheck.RISCV64.Outcome s t xs) :
      Journey base sc s e t
  | append {s u t e f} (left : Journey base sc s e u) (right : Journey base sc u f t) :
      Journey base sc s (e ++ f) t

def Station (l : Layout) (arg : Input) (base : Addr) (a : CPU) (i : Option Phase) (s : CPU) : Prop :=
  match i with
  | some ph => At l arg base a s ph
  | none => AtExit l arg base a s

def Step (l : Layout) (arg : Input) (base : Addr) (sc : BorrowScope) (a b : CPU)
    (i j : Option Phase) (budget : Nat) : Prop :=
  ∀ {s t}, Station l arg base a i s → Station l arg base b i t →
    ∃ e u v, List.length e ≤ budget ∧ Journey base sc s e u ∧ Journey base sc t e v ∧
      Station l arg base a j u ∧ Station l arg base b j v

theorem Step.compose {i j k : Option Phase} {m n : Nat}
    (x : Step l arg base sc a b i j m) (y : Step l arg base sc a b j k n) :
    Step l arg base sc a b i k (m+n) := by
  intro s t h r
  obtain ⟨e,u,v,len,p,q,f,g⟩ := x h r
  obtain ⟨z,a',b',len',p',q',f',g'⟩ := y f g
  exact ⟨e ++ z,a',b',by rw [List.length_append];exact Nat.add_le_add len len',
    .append p p',.append q q',f',g'⟩

#print axioms Setup
#print axioms Journey

#print axioms Step.compose

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
