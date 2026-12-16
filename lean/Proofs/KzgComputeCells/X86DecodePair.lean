import Proofs.KzgComputeCells.X86Dual

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word HmacRoutine)
open Crypto.Kzg.FrPow.X86_64 (region_data)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event ReportedAccess savedReg platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

theorem serial_continue {base : Val} (c : Invocation base)
    {stop : Cpu} {middle : List Event}
    (work : LoopResult c (entered c.cpu) stop 0 middle) :
    SerialResult c (returned stop) (wrapperEvents enter c.cpu ++ middle ++ wrapperEvents leave stop) := by
  obtain ⟨last, returnedPC, stack, live, saved, status, memory⟩ := finish work.exit work.output
  have run := ((entry_path c).append work.path).append last
  refine ⟨run, ?_, status.trans work.status, work.output.with_memory memory,
    returnedPC, stack, live, saved, run.keeps_platform⟩
  simp only [List.length_append, wrapperEvents_length]
  have a : enter.length = 11 := by decide +kernel
  have b : leave.length = 8 := by decide +kernel
  have limit := work.budget
  omega

theorem serial_pair {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    ∃ x y events, SerialResult c x events ∧ SerialResult d y events := by
  obtain ⟨a,b,es,left,right⟩ := decoder_pair same (initialized c) (initialized d)
    (progress_start c)
    (progress_start d) (Nat.zero_le _)
  have l := serial_continue c left
  have r := serial_continue d right
  rw [← entry_matched same,← leave_matched same left.exit right.exit] at r
  exact ⟨_,_,_,l,r⟩

theorem decode_schedule {base : Val} (c : PhysicalInvocation base) (env : c.Environment)
    {s : Cpu} {events : List Event} (ran : SerialResult c.borrowed s events) :
    ∃ out, LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
      events.length ≤ 512 * c.n + 22 ∧ Result c.borrowed out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu c.n) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, run, same⟩ := schedule_path c env ran.path
  exact ⟨_, run, ran.bounded, transport_result ran m same, ran.path.borrowed_accesses c.borrowed.permissions⟩

#print axioms serial_pair
#print axioms decode_schedule
end Crypto.Kzg.BlobToPoly.X86_64
