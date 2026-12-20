import Proofs.KzgVerifyBlobKzgProof.RISCVHashSchedule
import Proofs.KzgVerifyBlobKzgProof.RISCVWalk
import Proofs.KzgVerifyBlobKzgProof.RISCVBranch
import Proofs.KzgVerifyBlobKzgProof.RISCVInspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {arg : VerifyImpl.Input}
variable {img : Crypto.Kzg.Challenge.RISCV64.Image}

open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
variable {e f : Log} {ops : Trace} {m n d : Machine} {x y u z r o : CPU}
  {ctx left right : Ambient sc} {tick limit : Nat}


inductive Local (base : Addr) (sc : BorrowScope) : CPU → Log → CPU → Prop where
  | wrapper {s e t} (run : Replay base s e t) : Local base sc s (nativeEvents e) t
  | parse {s e t} (run : Parsing base s e t) : Local base sc s (nativeEvents e) t
  | worker {s e t} (run : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Journey (base + BitVec.ofInt 64 (delta .verify)) sc s e t) : Local base sc s e t

inductive Journey (base : Addr) (ctx : Ambient sc) :
    Nat → Machine → CPU → CPU → Log → Machine → CPU → CPU → Prop where
  | known {i m s x e n t y} (serial : Local base sc s e t)
      (run : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled ctx i m x e n y) :
      Journey base ctx i m s x e n t y
  | hash {i m s x es n t y} (serial : Hashing base s es t)
      (run : Crypto.Kzg.Challenge.RISCV64.ScheduledHash ctx i m x es n y) :
      Journey base ctx i m s x (nativeEvents es) n t y
  | evaluate {i m s x es n t y} (run : Evaluating base ctx i m s x es n t y) :
      Journey base ctx i m s x (nativeEvents es) n t y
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

theorem Local.realize (p : Program img l v base sc a)
    (start : Effect l v (stack a) (memory a) (memory s))
    (h : Local base sc s e t) : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Realized ctx s e t := by
  have grants := p.granted start
  cases h with
  | wrapper path => exact .regular (wrapper_walk path (p.text start)) grants
  | parse run => exact .regular run.walk grants
  | worker path => exact (path.realize p.images grants).1

theorem Local.follow (p : Program img l v base sc a)
    (start : Effect l v (stack a) (memory a) (memory s))
    (h : Local base sc s e t) (before : Live sc m s x) (ctx : Ambient sc) (tick : Nat) :
    ∃ n y, Run base ctx tick m s x e n t y := by
  obtain ⟨n,y,path,live,sys,rights⟩ := (h.realize (ctx := ctx) p start).run tick before
  exact ⟨n,y,.known h path,live,sys,rights⟩

theorem Hashing.follow (p : Program img l v base sc a)
    (start : Effect l v (stack a) (memory a) (memory s))
    (h : Hashing base s ops t) (before : Live sc m s x) (ctx : Ambient sc) (tick : Nat) :
    ∃ n y, Run base ctx tick m s x (nativeEvents ops) n t y := by
  cases h with
  | pass path =>
    obtain ⟨n,y,run,live,sys,rights⟩ := path.schedule (p.granted start) ctx tick before
    exact ⟨n,y,.hash (.pass path) run,live,sys,rights⟩

theorem Evaluation.run (h : Evaluation base ctx tick m s x ops n t y) :
    Run base ctx tick m s x (nativeEvents ops) n t y :=
  ⟨.evaluate h.path,h.live,h.system,h.rights⟩

#print axioms Hashing.follow
#print axioms Evaluation.run
#print axioms Run.append
#print axioms Local.realize
#print axioms Local.follow

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
