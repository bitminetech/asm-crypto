import Proofs.KzgComputeCellsAndKzgProofs.RISCVGate
import Proofs.KzgComputeCellsAndKzgProofs.RISCVPair
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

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
  | coeff {es f m n u out limit} (prev : History c env es m u)
      {h : AtCall c u} {args : CoeffArgs base s u size} {canonical}
      {board : ScalarBoard m} {initial : StateAgrees m u}
      (run : CoeffRun h args canonical env es.length board initial limit f n out)
      : History c env (es ++ f) n out
  | fk20 {es f m n u out} (prev : History c env es m u)
      {st : EthLib.Cryptography.Kzg.TrustedSetup} {g : Gate c st u}
      {board : ScalarBoard m} {initial : StateAgrees m u}
      (run : Gate.Run g env es.length board initial f n out)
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
  exact (by decide : 22 ≤ 32)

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

theorem Checked.coeff (p : Checked c env k es m u)
    {h : AtCall c u} {args : CoeffArgs base s u size} {canonical} {limit : Nat}
    {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : CoeffRun h args canonical env es.length board initial limit f n out) : Checked c env (k + limit) (es ++ f) n out :=
  p.add (.coeff p.path run) run.allowed run.bound run.state run.system

theorem Checked.fk20 (p : Checked c env k es m u)
    {st : EthLib.Cryptography.Kzg.TrustedSetup} {g : Gate c st u}
    {board : ScalarBoard m} {initial : StateAgrees m u}
    (run : Gate.Run g env es.length board initial f n out) : Checked c env (k + Crypto.Kzg.Fk20.RISCV64.Session.instructionBound) (es ++ f) n out :=
  p.add (.fk20 p.path run) run.allowed run.bound run.state run.system

#print axioms Checked.parse
#print axioms Checked.fk20

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
