import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Blocks
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (BorrowScope CallAccess Authority)
open Crypto.X86_64 (Event ReportedAccess Environment)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Baseline (KeepsBorrowed)
open Crypto.Keccak256 (byteLength)

abbrev Trace := List Event
abbrev ReplayAt (base : Val) := LinkedReplay (mainFamily base)
def Allowed (scope : BorrowScope) (es : Trace) :=
  ∀ e ∈ es, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)

variable {s u : Cpu} {base : BitVec 64} {scope : BorrowScope} {es : Trace}

namespace Block

def eval (block : Block) (s : Cpu) := execute block.code s
def trace (block : Block) (s : Cpu) := parentTrace block.code s

theorem trace_length (block : Block) (s : Cpu) : (block.trace s).length = block.code.length := by
  unfold trace
  induction block.code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace,List.length_cons,ih]

theorem trace_bound (block : Block) (s : Cpu) : (block.trace s).length ≤ 32 :=
  (block.trace_length s).le.trans block.bound

theorem replay (block : Block) (pc : s.rip = base + BitVec.ofNat 64 block.offset)
    {a : Authority} (code : loaded x86Instructions base s)
    (rights : CodeAuthority x86Instructions base a) (data : Grants a block.code s)
    (live : (block.eval s).ms = none) :
    ReplayAt base a s (block.trace s) (block.eval s) :=
  fragment_replay block.checked pc code rights data live

end Block

theorem schedule {a : Authority} (env : Environment scope) (tick : Nat)
    (permissions : ScopedAuthority scope a)
    (held : ∀ j < byteLength x86Instructions, scope.protected (base + BitVec.ofNat 64 j))
    (path : ReplayAt base a s es u) :
    ∃ m, LinkedSchedule (mainFamily base) a env tick s es {u with mem := m} ∧
      KeepsBorrowed scope u.mem.read m.read ∧ Allowed scope es := by
  obtain ⟨m,run,kept⟩ := path.scheduled env permissions (fun _ => held) tick s.mem (KeepsBorrowed.refl _ _)
  have init : ({s with mem := s.mem} : Cpu) = s := by cases s;rfl
  rw [init] at run
  exact ⟨m,run,kept,path.borrowed_accesses permissions⟩

#print axioms Block.replay
#print axioms Block.trace_bound
#print axioms schedule
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
