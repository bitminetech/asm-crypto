import Proofs.KzgBlobToKzgCommitment.RISCVLinearRun
import Proofs.KzgBlobToKzgCommitment.RISCVEncodePair
import Proofs.KzgBlobToKzgCommitment.RISCVPair
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

def parserBound : Nat := 2048 * 4096 + 36

inductive History {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) : Trace → Machine → CPU → Prop where
  | start {n u} (first : Entered c env n u)
      : History c env (opening s) n u
  | wrap {es f m n u out} (prev : History c env es m u)
      (edge : Step env es.length m u f n out)
      : History c env (es ++ f) n out
  | parse {es f m n u out} (prev : History c env es m u)
      {h : AtCall c u} {args : ParseArgs base s u size}
      {board : ScalarBoard m} {initial : StateAgrees m u}
      (run : ParseRun h args env es.length board initial f n out)
      : History c env (es ++ f) n out
  | linear {es f m n u out} (prev : History c env es m u)
      (run : LinearRun c env es.length m u f n out)
      : History c env (es ++ f) n out
  | compress {es f m n u out} (prev : History c env es m u)
      {e : Encoding c u}
      {board : ScalarBoard m} {initial : StateAgrees m u}
      (run : Encoded e env es.length board initial f n out)
      : History c env (es ++ f) n out

structure Checked {base : Addr} {s : CPU} {size : Nat}
    (c : Invocation rom base s size) (env : Environment rom base s size) (k : Nat)
    (es : Trace) (m : Machine) (u : CPU) : Prop where
  path : History c env es m u
  allowed : Allowed rom base s size es
  bound : es.length ≤ k
  state : StateAgrees m u
  system : SystemRegistersAgree env.machine m

variable {base : Addr} {s u out : CPU} {size k : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {m n : Machine} {es f : Trace}

theorem opening_bound (c : Invocation rom base s size) : (opening s).length ≤ 32 := by
  rw [opening,first_trace]
  exact (by decide : 21 ≤ 32)

theorem Entered.history (first : Entered c env m u) :
    Checked c env 32 (opening s) m u :=
  ⟨.start first,first.run.access,opening_bound c,first.run.state,first.run.system⟩

theorem Checked.add {j : Nat} (p : Checked c env k es m u)
    (path : History c env (es ++ f) n out) (access : Allowed rom base s size f)
    (limit : f.length ≤ j) (alive : StateAgrees n out) (system : SystemRegistersAgree m n) :
    Checked c env (k + j) (es ++ f) n out :=
  ⟨path,fun event h => (List.mem_append.mp h).elim (p.allowed event) (access event),
    by rw [List.length_append];exact Nat.add_le_add p.bound limit,alive,p.system.trans system⟩

theorem Checked.step (p : Checked c env k es m u)
    (edge : Step env es.length m u f n out) (limit : f.length ≤ 8) :
    Checked c env (k + 8) (es ++ f) n out :=
  p.add (.wrap p.path edge) edge.access limit edge.state edge.system

theorem Checked.parse (p : Checked c env k es m u)
    {h : AtCall c u} {args : ParseArgs base s u size}
    {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : ParseRun h args env es.length board initial f n out) : Checked c env (k + parserBound) (es ++ f) n out :=
  p.add (.parse p.path run) run.allowed run.bound run.path.2.1 run.path.2.2

theorem Checked.linear (p : Checked c env k es m u)
    (run : LinearRun c env es.length m u f n out)
    {j : Nat} (bound : f.length ≤ j) : Checked c env (k + j) (es ++ f) n out :=
  p.add (.linear p.path run) run.rights bound run.state run.system

theorem Checked.compress (p : Checked c env k es m u)
    {e : Encoding c u}
    {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : Encoded e env es.length board initial f n out)
    {j : Nat} (bound : f.length ≤ j) : Checked c env (k + j) (es ++ f) n out :=
  p.add (.compress p.path run) run.allowed bound run.agrees run.system

#print axioms Checked.compress

end Crypto.Kzg.BlobToKzgCommitment.RISCV64
