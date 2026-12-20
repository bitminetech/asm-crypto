import Proofs.KzgVerifyBlobKzgProof.X86HashRun
import Proofs.KzgChallenge.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event ReportedAccess ScheduledExecution)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)


open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open private wrapper_held digest_held hash_access from Proofs.KzgChallenge.X86Schedule

variable {image : Image} {base : Val} {c : FullInvocation image base} {sc : BorrowScope}

structure Parent (c : FullInvocation image base) (sc : BorrowScope) : Prop where
  held : ∀ q, (scope image base c.cpu).protected q → sc.protected q
  own : ∀ q, (scope image base c.cpu).exclusive q → sc.exclusive q

theorem Parent.access (p : Parent c sc) {a} (h : CallAccess (scope image base c.cpu) a) : CallAccess sc a :=
  ⟨fun q hq => p.held q (h.1 q hq),fun q hq => p.own q (h.2.1 q hq),h.2.2⟩

theorem Parent.grants (p : Parent c sc) {a} (g : ScopedAuthority (scope image base c.cpu) a) :
    ScopedAuthority sc a :=
  ⟨fun q h => p.held q (g.read q h),fun q h => p.own q (g.write q h),fun q h => p.held q (g.exec q h)⟩

def BorrowedHash (image : Image) (base : Val)
    {sc : BorrowScope} (env : Environment sc) (tick : Nat) (s : Cpu) (trace : List Event) (out : Cpu) : Prop :=
  let addr := callTarget image base true
  if image.accelerated then
    ∃ events, Crypto.X86_64.SHA.runScheduled addr
      (Crypto.HMACSHA256.X86_64.acceleratedSHAEnvironment env) trace.length tick s = some (out, events) ∧
      trace = events.map recordSHA
  else ScheduledExecution addr env tick s trace out

private theorem borrowed_hash {image : Image} {base : Val} {c : FullInvocation image base}
    {a b : Cpu} {trace : List Event} (p : Parent c sc) (env : Environment sc)
    (run : HashRun c.toInvocation a b trace) (tick : Nat) (m : Mem)
    (same : KeepsBorrowed sc a.mem.read m.read) :
    ∃ final, BorrowedHash image base env tick {a with mem := m} trace {b with mem := final} ∧
      KeepsBorrowed sc b.mem.read final.read ∧
      ∀ e ∈ trace, CallAccess sc (eventAccess e) := by
  cases run with
  | scalar slow ran =>
    have access := fun e h => p.access (hash_access (c := c) ran e h)
    obtain ⟨final, path, frame⟩ := ran.execution.schedule env access tick m same
    exact ⟨final, by simpa only [BorrowedHash, slow, Bool.false_eq_true, if_false] using path, frame, access⟩
  | sha fast ran holds stores =>
    obtain ⟨final, path, frame, access⟩ := Accelerated.schedule ran env (fun q h => p.held q (holds q h)) (fun q h => p.own q (stores q h)) tick m same
    refine ⟨final, ?_, frame, ?_⟩
    · simp only [BorrowedHash, fast, if_true, List.length_map]
      exact ⟨_, path, rfl⟩
    · intro e member
      obtain ⟨event, seen, rfl⟩ := List.mem_map.mp member
      exact access event seen

set_option maxHeartbeats 5000000 in

inductive NestedHash (image : Image) (base : Val) (env : Environment sc) :
    Nat → Cpu → List Event → Cpu → Prop where
  | stages {head sha edge body tail : List Event} {s inner hashed called done out : Cpu}
      {tick : Nat} (c : FullInvocation image base) (a : Authority)
      (start : LinkedSchedule (family image base) c.authority env tick s head inner)
      (hash : BorrowedHash image base env (tick + head.length) inner sha hashed)
      (move : LinkedSchedule (family image base) c.authority env (tick + head.length + sha.length) hashed edge called)
      (child : Crypto.Kzg.FrFromDigest.X86_64.LinkedSchedule (callTarget image base false) a env
        (tick + head.length + sha.length + edge.length) called body done)
      (last : LinkedSchedule (family image base) c.authority env
        (tick + head.length + sha.length + edge.length + body.length) done tail out) :
      NestedHash image base env tick s (head ++ sha ++ edge ++ body ++ tail) out

theorem BlobRun.scheduled {es out} (h : BlobRun c out es) (p : Parent c sc)
    (env : Environment sc) (tick : Nat) (m : Mem) (same : KeepsBorrowed sc c.cpu.mem.read m.read) :
    ∃ n, NestedHash image base env tick {c.cpu with mem := m} es {out with mem := n} ∧
      KeepsBorrowed sc out.mem.read n.read ∧ ∀ e ∈ es, CallAccess sc (eventAccess e) := by
  obtain ⟨head,sha,edge,body,tail,ready,inner,hashed,before,run,callee,d,f,rfl⟩ := h.path
  have rights := p.grants c.grants
  have nested := p.grants d.authority
  have code := fun r i j => p.held _ (wrapper_held c r i j)
  have digest := fun r i j => p.held _ (digest_held c r i j)
  obtain ⟨ah, hr, he⟩ := run.entry.scheduled env rights code tick m same
  obtain ⟨as', sr, se, middle⟩ := borrowed_hash p env run.hashRun (tick + head.length) ah he
  obtain ⟨ae, er, ee⟩ := d.linked.scheduled env rights code (tick + head.length + sha.length) as' se
  obtain ⟨ac, cr, ce⟩ := d.native.linked.scheduled env nested digest (tick + head.length + sha.length + edge.length) ae ee
  rw [← d.outputState] at cr ce
  obtain ⟨at', tr, te⟩ := f.path.scheduled env rights code
    (tick + head.length + sha.length + edge.length + body.length) ac ce
  refine ⟨at',.stages c callee.serialAuthority hr sr er cr tr,te,?_⟩
  intro e seen
  simp only [List.mem_append] at seen
  rcases seen with ((((hit | hit) | hit) | hit) | hit)
  · exact run.entry.borrowed_accesses rights _ hit
  · exact middle _ hit
  · exact d.linked.borrowed_accesses rights _ hit
  · exact d.native.linked.borrowed_accesses nested _ hit
  · exact f.path.borrowed_accesses rights _ hit

#print axioms Parent.access
#print axioms Parent.grants
#print axioms BlobRun.scheduled

end Crypto.Kzg.Challenge.X86_64
