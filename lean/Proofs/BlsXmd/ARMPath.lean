import Proofs.BlsXmd.ARMHashPost
import Proofs.ARM64.ImportedConfidentialCall

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 680000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.HMACSHA256.ARM64 (ShaCallResult sha_actual_call)

/-- Scalar instructions execute in the linked program, including portable SHA.
    The SHA2 implementation uses the imported SIMD stepper and its access trace. -/
inductive Path {α : Type} (text : α → Program) (sc : BorrowScope) (fast : Bool)
    (base : Address) : CPU → List InstructionObservation → CPU → Prop where
  | localRun {s out events} (ran : LinkedExecution text s events out)
      (access : ∀ e ∈ events, CallAccess sc (observedAccessEvent e))
      (frame : ∀ p, ¬sc.exclusive p → out.mem.cells p = s.mem.cells p) :
      Path text sc fast base s events out
  | accelerated {s out a events} (speed : fast = true)
      (ready : HashReady sc true base s a)
      (ran : Accelerated.Hash base s out a (Accelerated.authority sc base) events) :
      Path text sc fast base s (events.map Crypto.ARM64.SHA.Event.observation) out
  | append {s mid out head tail}
      (first : Path text sc fast base s head mid) (last : Path text sc fast base mid tail out) :
      Path text sc fast base s (head ++ tail) out

variable {α : Type} {text : α → Program} {sc : BorrowScope} {fast : Bool} {base : Address}
  {s out t other : CPU} {events trace : List InstructionObservation} {a b : ByteArray}

theorem lift_linked (fast : Bool) (base : Address) {seen : CPU}
    (ran : LinkedExecution text (view sc s) events seen) :
    ∃ out, Path text sc fast base s events out ∧ seen = view sc out := by
  have access := ran.borrowed_accesses (view_scoped sc s.mem)
  obtain ⟨out,run,eq,frame⟩ := restore_linked_path ran s rfl
  exact ⟨out,.localRun run access frame,eq⟩

theorem Path.frame (path : Path text sc fast base s events out)
    (p : Address) (away : ¬sc.exclusive p) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | localRun _ _ same => exact same p away
  | append _ _ ih ih' => exact ih'.trans ih
  | @accelerated s out a events _ ready ran =>
    apply ran.result.frame
    · apply caller_outside_delta _ ran.entry.memory.frameValid
      rw [Accelerated.stack_slice]
      intro hit
      exact away (ready.stackHeld p (Crypto.HMACSHA256.regionSlice_inside _ _ _ ready.stack
        (by change _ ≤ 416;decide) p hit))
    · exact caller_outside_delta _ ready.output p (fun h => away (ready.outHeld p h))

inductive HashRun (sc : BorrowScope) (base : Address) (s : CPU) (a : ByteArray) :
    Bool → CPU → List InstructionObservation → Prop where
  | scalar {out events} (call : ShaCallResult base (view sc s) (view sc out) (packet a) events) :
      HashRun sc base s a false out events
  | fast {out events} (ran : Accelerated.Hash base s out a (Accelerated.authority sc base) events) :
      HashRun sc base s a true out (events.map Crypto.ARM64.SHA.Event.observation)

theorem hash_invoke {child : α}
    (binding : text child = hashCode fast base)
    (r : HashReady sc fast base (view sc s) a)
    (loaded : (hashCode fast base).CodeLoaded s.mem) :
    ∃ out events, Path text sc fast base s events out ∧ HashRun sc base s a fast out events ∧
      HashPost sc fast (view sc s) (view sc out) a := by
  cases fast with
  | false =>
    obtain ⟨after,events,call⟩ := sha_actual_call r.scalar
    have linked := scalar_linked (text := text) (sha := child) (base := base)
      (by simpa only [hashCode,Bool.false_eq_true,if_false] using binding) call
    have post := scalar_post r (view_scoped sc s.mem) linked call
    obtain ⟨out,run,eq⟩ := lift_linked false base linked
    subst after
    exact ⟨out,events,run,.scalar call,post⟩
  | true =>
    have real := r.real loaded
    obtain ⟨entry,_,_⟩ := Accelerated.establish real
    obtain ⟨out,events,ran⟩ := Accelerated.execute entry
    exact ⟨out,_,.accelerated rfl real ran,.fast ran,fast_post real ran⟩

theorem HashRun.public (left : HashRun sc base s a fast out events) {sc' : BorrowScope}
    (right : HashRun sc' base t b fast other trace)
    (size : a.size = b.size) (stack : s.sp = t.sp)
    (src : s.readReg64 .x0 = t.readReg64 .x0) (dst : s.readReg64 .x1 = t.readReg64 .x1)
    (link : s.readReg64 .lr = t.readReg64 .lr) : events = trace := by
  cases left with
  | scalar one =>
    cases right with
    | scalar two =>
      obtain ⟨lExtent,lEntry⟩ := one.caller
      obtain ⟨rExtent,rEntry⟩ := two.caller
      have agree : SamePublicCall (view sc s) (view sc' t) :=
        ⟨src,dst,stack,link,lEntry.offsetValue.trans rEntry.offsetValue.symm⟩
      exact (sha256_observations_equal base _ _ _ _
        (caller_entry_inputs _ _ _ lExtent lEntry) (caller_entry_inputs _ _ _ rExtent rEntry)
        agree size _ _ _ _ one.trace two.trace).1
  | fast one =>
    cases right with
    | fast two => rw [Accelerated.same_trace one two size stack src dst link]

#print axioms lift_linked
#print axioms Path.frame
#print axioms hash_invoke
#print axioms HashRun.public

end Crypto.BlsXmd.ARM64
