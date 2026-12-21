import Proofs.KzgBatchImages.X86IndexFlow

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.IndexCheck.X86_64

open Crypto.Baseline
open Crypto.KzgCellIndices.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch (ListBuffer)
open X86
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read64)
open Crypto.Poly1305.X86_64 (loaded DataPermitted Replay ScheduledExecution observations)

open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (platformState savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference.KzgCellIndices (check check_number_upstream)

namespace Entry
variable {b : ListBuffer} {q : Request} {root sp : Address} {s : Cpu}

private def readOnly (authority : Authority) : Authority :=
  { authority with writable := fun _ => False }

private theorem replay_restore_authority {base : Val} {authority : Authority} {s out : Cpu}
    {code : List Instr} {events : List Event}
    (run : Replay instructions base (readOnly authority) s code events out) :
    Replay instructions base authority s code events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    refine .step live fetched form observed ⟨grants.1, ?_⟩ ih
    intro access member p byte
    have allowed := grants.2 access member p byte
    refine ⟨allowed.1, ?_⟩
    split <;> rename_i writes
    · have impossible : False := by simpa only [if_pos writes, readOnly] using allowed.2
      exact impossible.elim
    · simpa only [if_neg writes, readOnly] using allowed.2

private theorem reads_all {base : Val} (call : Invocation base) (j : Nat) (inside : j < inputCount call.cpu) :
    DataPermitted call.authority ⟨false, call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * j), 8⟩ := by
  intro p byte
  obtain ⟨i, fit, rfl⟩ := byte
  change i < 8 at fit
  apply call.inputReadable
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.extent _ (by change 8 * j + i < 8 * inputCount call.cpu; omega)

def serial (q : Request) (s : Cpu) := execute (pointerCode q.indices) s

theorem native (h : Entry b q root sp s) :
    let out := serial q s
    Replay instructions (target q root) h.authority s (pointerCode q.indices) (trace b q root sp) out ∧
    out.mem = s.mem ∧ out.rip = resume q root ∧ q.Result (out.regs.get .rax) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    platformState out = platformState s ∧
    ∀ r : Fin 6, out.regs.get (savedReg r) = s.regs.get (savedReg r) := by
  have code : CodeAuthority instructions (target q root) (readOnly h.authority) :=
    ⟨h.executable,fun _ _ h => h⟩
  obtain ⟨es,ro,effect,platform,regs⟩ := pointer_native s (readOnly h.authority) h.pc h.live
    h.loadedCode code (h.executable 8 (by decide)).1 (h.executable 27 (by decide)).1
    (h.executable 33 (by decide)).1 h.call.link h.call.retReadable h.call.countReadable
    (reads_all h.call)
  have replay := replay_restore_authority ro
  have seen : es = trace b q root sp := by
    rw [replay.observations_eq]
    have obs := pointer_observes (target q root) s h.pc h.live
      (h.executable 8 (by decide)).1 (h.executable 27 (by decide)).1 (h.executable 33 (by decide)).1
    change observations (pointerCode (publicInput s)) s =
      (s.rip,loadCount,[⟨false,s.regs.get .rsi,8⟩]) ::
      invocationTrace (s.rip + 3) (s.regs.get .rdi) (s.regs.get .rsp) (publicInput s) at obs
    refine obs.trans ?_
    rw [h.pc,h.countPtr,h.ptr,h.decode,h.stack]
    rfl
  subst es
  change Outcome s (execute (pointerCode (publicInput s)) s)
    (check (publicInput s)) at effect
  dsimp only [serial]
  rw [← h.decode]
  refine ⟨replay,effect.memory,effect.returnTo.trans h.link,?_,effect.stack,effect.running,platform,regs⟩
  rw [effect.value,check_number_upstream]
  rw [h.decode]
  exact Request.result h.accepted

private theorem scanCost (pc ptr sp : Address)
    (xs : List Crypto.Reference.KzgCellIndices.IndexBytes) :
    (scanTrace pc ptr sp xs).length ≤ 5 * xs.length + 2 := by
  induction xs generalizing pc ptr with
  | nil => exact Nat.le_refl 2
  | cons a xs ih =>
    simp only [scanTrace,List.length_cons,List.length_append,List.length_nil]
    split
    · simp only [List.length_append,List.length_cons,List.length_nil]
      have := ih (pc + if xs.isEmpty then 19 else 0) (ptr + 8)
      omega
    · simp only [finishTrace,List.length_cons,List.length_nil]
      omega

theorem traceCost (b : ListBuffer) (q : Request) (root sp : Address) :
    (trace b q root sp).length ≤ 5 * q.indices.length + 5 := by
  simp only [trace,invocationTrace,List.length_cons,List.length_append,List.length_nil]
  have := scanCost (target q root + 3 + if q.indices.isEmpty then 24 else 5) (data b q) sp q.indices
  omega

#print axioms traceCost
#print axioms native
end Entry
end Crypto.Kzg.BatchImages.IndexCheck.X86_64
