import Proofs.KzgVerifyKzgProof.RISCVWalk
import Proofs.KzgVerifyKzgProof.RISCVBranch
import Proofs.KzgVerifyKzgProof.RISCVInspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {arg : VerifyImpl.Input}

open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
variable {e f : Log} {ops : Trace} {m n d : Machine} {x y u z r o : CPU}
  {ctx left right : Ambient sc} {tick limit : Nat}


inductive Local (base : Addr) (sc : BorrowScope) : CPU → Log → CPU → Prop where
  | wrapper {s e t} (run : Replay base s e t) : Local base sc s (nativeEvents e) t
  | scalar {s e t} (c : Phase) (which : c.scalar) (w : Crypto.Kzg.BlobToPoly.RISCV64.Parser.Passing (base + BitVec.ofInt 64 (delta c)) s)
      (run : Crypto.Kzg.VerifyKzgProof.RISCV64.Scalar.Execution w e t) : Local base sc s (nativeEvents e) t
  | worker {s e t} (run : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Journey (base + BitVec.ofInt 64 (delta .verify)) sc s e t) : Local base sc s e t

inductive Journey (base : Addr) (ctx : Ambient sc) :
    Nat → Machine → CPU → CPU → Log → Machine → CPU → CPU → Prop where
  | known {i m s x e n t y} (serial : Local base sc s e t)
      (run : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled ctx i m x e n y) :
      Journey base ctx i m s x e n t y
  | point {i m s x es n t y} (c : Phase) (which : c.point)
      (pc : x.pc = base + BitVec.ofInt 64 (delta c))
      (run : KzgValidateG1.RISCV64.Execution ctx.schedule i m x es n y)
      (patched : t = Crypto.BlsCoreVerify.RISCV64.Stages.keyAfter (KzgValidateG1.RISCV64.scopeAt (base + BitVec.ofInt 64 (delta c)) x) s y) :
      Journey base ctx i m s x (es.map Point.row) n t y
  | append {i m s x e n t y f d z u} (first : Journey base ctx i m s x e n t y)
      (last : Journey base ctx (i + e.length) n t y f d z u) :
      Journey base ctx i m s x (e ++ f) d z u

structure Run (base : Addr) (ctx : Ambient sc) (tick : Nat) (m : Machine) (s x : CPU)
    (e : Log) (n : Machine) (t y : CPU) : Prop where
  path : Journey base ctx tick m s x e n t y
  live : Live sc n t y
  system : SystemRegistersAgree m n
  rights : Allowed sc e

theorem Run.append (h : Run base ctx tick m s x e n t y)
    (g : Run base ctx (tick + e.length) n t y f d z u) :
    Run base ctx tick m s x (e ++ f) d z u :=
  ⟨.append h.path g.path,g.live,h.system.trans g.system,
    fun row hr => (List.mem_append.mp hr).elim (h.rights row) (g.rights row)⟩

theorem Local.realize (p : Program l v base sc a)
    (start : Effect l v (stack a) (memory a) (memory s))
    (h : Local base sc s e t) : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Realized ctx s e t := by
  have grants := p.granted start
  cases h with
  | wrapper path => exact .regular (wrapper_walk path (p.text start)) grants
  | scalar _ _ w run =>
    exact .regular (scalar_walk run.path (fun i => ⟨w.image i,w.executable i⟩)) grants
  | worker path => exact (path.realize p.images grants).1

theorem Local.follow (p : Program l v base sc a)
    (start : Effect l v (stack a) (memory a) (memory s))
    (h : Local base sc s e t) (before : Live sc m s x) (ctx : Ambient sc) (tick : Nat) :
    ∃ n y, Run base ctx tick m s x e n t y := by
  obtain ⟨n,y,path,live,sys,rights⟩ := (h.realize (ctx := ctx) p start).run tick before
  exact ⟨n,y,.known h path,live,sys,rights⟩

#print axioms Run.append
#print axioms Local.realize
#print axioms Local.follow

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
