import Proofs.RISCV64.Generated.SailSHA256Decode
import Proofs.RISCV64.SailExecution
import Proofs.RISCV64.CallResults

namespace Crypto.RISCV64.SailPort

theorem sha_certificate (m : Machine) (profile : DecodeProfile m) (off : Nat)
    (mem : off ∈ shaStarts) : SHAImageDecodeAt m off := by
  apply sha256DecodeAtStarts m profile off
  simpa only [shaStarts, sha256DecodeStartsComplete, Option.getD_some] using mem

theorem sha_call_path {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry base s message extent) :
    ∃ out, ImageExecution base s (callCode message.bytes.size) out ∧
      PermittedPath base s (callCode message.bytes.size) ∧ CallResult s out message ∧ FrameResult s out := by
  obtain ⟨out, runs, result, frame⟩ := caller_result base s message extent entry
  obtain ⟨inputs, grants⟩ := entry.decoded_layout
  obtain ⟨serial, execution, _⟩ := serial_sha256 base s message.bytes inputs entry.output_outside
  have path := execution.decoded
  have data := call_initial_data_permitted base s message.bytes inputs grants
  have allowed := path.initial_permitted s.mem (by have := entry.imageAligned; omega) entry.textExecute data
  have perms := permittedPath_of_accesses base s _ entry.loaded entry.imageReadOnly allowed
  have checked := path.to_first_return perms (call_has_return message.bytes.size)
  have budget : (callCode message.bytes.size).length = callSteps message.bytes.size := call_instruction_count _
  rw [budget, runs] at checked
  have same := Option.some.inj checked
  subst serial
  exact ⟨out,path,perms,result,frame⟩

/-- The linked scalar SHA-256 returns through Sail's RAM fetch, runtime
decoder and instruction executions, for every admitted message and layout. -/
theorem sha256_sail_call_full {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry base s message extent) (place : CallerPlacement base s extent)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final out, (runToReturn (callSteps message.bytes.size)).run m = .ok true final ∧
      StateAgrees final out ∧ SystemRegistersAgree m final ∧ CallResult s out message ∧ FrameResult s out := by
  obtain ⟨out,path,perms,result,frame⟩ := sha_call_path entry
  have start : (s.pc-base).toNat ∈ shaStarts := by simpa [entry.pc] using sha_entry_boundary
  obtain ⟨final,ran,agree,system⟩ := run_image path perms (call_has_return _) place.imageWindow
    entry.imageAligned place.fetchExecutable (place.access_trace entry) start sha_certificate board view
  rw [call_instruction_count] at ran
  exact ⟨final,out,ran,agree,system,result,frame⟩

theorem sha256_sail_call {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : CallerEntry base s message extent) (place : CallerPlacement base s extent)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final out, (runToReturn (callSteps message.bytes.size)).run m = .ok true final ∧
      StateAgrees final out ∧ CallResult s out message ∧ FrameResult s out := by
  obtain ⟨final, out, ran, agree, _, result, frame⟩ := sha256_sail_call_full entry place board view
  exact ⟨final, out, ran, agree, result, frame⟩

end Crypto.RISCV64.SailPort
