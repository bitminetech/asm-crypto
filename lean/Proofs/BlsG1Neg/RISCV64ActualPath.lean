import Proofs.BlsG1Neg.RISCV64ActualCodeFrame

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (DataGrants Replay execute fragment_replay)

structure Executed {base : Addr} (c : Invocation base) (early middle late : List (List Access)) : Prop where
  path : Path base c.cpu (called c.cpu) (afterFp c.cpu) (complete c.cpu) (wrapperPrefix ++ [call]) early middle late

private theorem call_grants (s : CPU) : DataGrants [call] s := ⟨rfl, True.intro⟩

set_option maxRecDepth 8192 in
theorem native_path {base : Addr} (c : Invocation base) :
    ∃ early middle late, Executed c early middle late := by
  obtain ⟨a, writes⟩ := prefix_replay c.cpu c.pc c.wrapperLoaded c.code_grants (invocation_grants c)
  obtain ⟨loadedImage, granted⟩ := writes.keeps_code c.wrapperLoaded c.code_grants
  have atCall : (prepared c.cpu).pc = base + BitVec.ofNat 64 116 := by
    rw [prepared_pc, c.pc]
  obtain ⟨edge, jump⟩ := fragment_replay call_checked atCall loadedImage granted (call_grants _)
  have edgePath : Replay image base (prepared c.cpu) [call] edge (called c.cpu) := jump
  have entered := writes.append edgePath
  obtain ⟨calleeLoaded, calleeCode⟩ := replay_keeps_code entered c.calleeLoaded c.callee_code_grants
  obtain ⟨wrapperLoaded, wrapperCode⟩ := entered.keeps_code c.wrapperLoaded c.code_grants
  have pc : (called c.cpu).pc = calleeBase base + BitVec.ofNat 64 0 := by simpa using c.ready.pc
  obtain ⟨fieldEvents, field⟩ := fragment_replay field_checked pc calleeLoaded calleeCode c.field_grants
  have fieldRun : Replay fpCode (calleeBase base) (called c.cpu) fpProgram fieldEvents (afterFp c.cpu) := field
  obtain ⟨resumed, resumedCode⟩ := replay_keeps_code fieldRun wrapperLoaded wrapperCode
  have retPC : (afterFp c.cpu).pc = base + BitVec.ofNat 64 120 := by
    rw [c.childSerial.2.1]; rfl
  obtain ⟨last, finished⟩ := fragment_replay return_checked retPC resumed resumedCode (epilogue_grants c)
  exact ⟨a ++ edge, fieldEvents, last, ⟨⟨entered, fieldRun, finished⟩⟩⟩

end Crypto.BlsG1Neg.RISCV64Actual
