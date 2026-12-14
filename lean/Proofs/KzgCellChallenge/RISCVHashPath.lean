import Proofs.KzgCellChallenge.RISCVHash
import Proofs.KzgCellChallenge.RISCVCallEdge
import Proofs.KzgCellChallenge.RISCVControl
import Proofs.KzgCellChallenge.RISCVHeaderState
import Proofs.KzgChallenge.RISCVHashPath

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.HMACSHA256.RISCV64 (ShaCode ProgramExecution)
open Crypto.Poly1305.RISCV64 (Op execute loaded CodeGrants Replay DataGrants fragment_replay)
open Crypto.Kzg.Challenge.RISCV64 (replay_frame replay_permissions replay_readable replay_writable)

structure TranscriptReady {image : Image} {base : Addr} (c : Invocation image base) (s : CPU) : Prop where
  encoding : TranscriptOutput s.mem (c.cpu.reg 12#5) c.args
  pc : s.pc = base + 530#64
  work : s.reg 19#5 = c.cpu.reg 12#5
  result : s.reg 9#5 = c.cpu.reg 10#5
  digest : s.reg 22#5 = (c.args.digest (c.cpu.reg 12#5)).base
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 112#64
  outsideWork : ∀ p, ¬(c.args.work (c.cpu.reg 12#5)).Contains p →
    s.mem.cells p = (framed c.cpu).mem.cells p

theorem call_arguments (s : CPU) (hash : Bool) :
    let t := execute (callArgs hash) s
    t.pc = s.pc + 4#64 ∧ t.reg (if hash then 10#5 else 11#5) = s.reg (if hash then 19#5 else 9#5) ∧
      t.reg (if hash then 11#5 else 10#5) = s.reg 22#5 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem := by
  cases hash <;>
    simp (config := {decide := true}) [callArgs, execute, scalar, liftInstruction, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_zero,
      BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

theorem prepared_edge {image : Image} {base : Addr} {s : CPU} (hash : Bool)
    (atArgs : s.pc = base + BitVec.ofNat 64 (if hash then 530 else 538))
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s) :
    let t := execute (callArgs hash) s
    ∃ events, Replay image.chunks base s (callArgs hash ++ [callOp image hash]) events (called image base hash t) := by
  let t := execute (callArgs hash) s
  have argExact : Crypto.Poly1305.RISCV64.checkFragment image.chunks (if hash then 530 else 538)
      (callArgs hash) = true := by
    have h := exact_arguments image
    cases hash
    · exact h.2.2.2.2.2.2
    · exact h.2.2.2.2.2.1
  have rights : DataGrants (callArgs hash) s := by cases hash <;> exact ⟨rfl, rfl, trivial⟩
  obtain ⟨argsEvents, argsPath⟩ := fragment_replay argExact atArgs code exec rights
  obtain ⟨readyCode, readyExec⟩ := argsPath.keeps_code code exec
  have pc : t.pc = base + BitVec.ofNat 64 (callOffset hash) := by
    rw [show t.pc = s.pc + 4#64 from (call_arguments s hash).1, atArgs, BitVec.add_assoc]
    cases hash <;> rfl
  exact ⟨_, argsPath.append (edge_path image base hash t pc readyCode readyExec)⟩

theorem call_entry {image : Image} {base : Addr} (hash : Bool) (s : CPU) :
    let out := called image base hash (execute (callArgs hash) s)
    out.pc = callTarget image base hash ∧ out.reg 1#5 = base + BitVec.ofNat 64 (callOffset hash + 4) ∧
      out.reg (if hash then 10#5 else 11#5) = s.reg (if hash then 19#5 else 9#5) ∧ out.reg (if hash then 11#5 else 10#5) = s.reg 22#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem := by
  have args := call_arguments s hash
  refine ⟨rfl, ?_, ?_, ?_, ?_, args.2.2.2.2⟩
  · cases hash <;>
      simp (config := {decide := true}) [called, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, callOffset]
  · cases hash <;> simpa (config := {decide := true}) [called, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set] using args.2.1
  · cases hash <;> simpa (config := {decide := true}) [called, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set] using args.2.2.1
  · simpa (config := {decide := true}) [called, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set] using args.2.2.2.1

theorem hash_code_retained {image : Image} {base : Addr} (c : Invocation image base) {s : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay image.chunks base c.cpu ops events s) :
    ShaCode (shaBase image base) s.mem := by
  have member : Crypto.RISCV64.callerImage (shaBase image base) ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by
    simp [shared, codeRegions]
  have noWrite (p : Addr) (held : (Crypto.RISCV64.callerImage (shaBase image base)).Contains p) :
      ¬c.scope.exclusive p := by
    rintro ⟨w, listed, hit⟩
    exact c.geometry.readWrite w listed _ member p ⟨hit, held⟩
  exact c.hash.preserved (fun p h => replay_frame run c.permissions p (noWrite p h))
    (replay_permissions run) (fun p n => replay_readable run p n)

structure NativeHashLinked {image : Image} {base : Addr} (c : Invocation image base)
    (state inner out : CPU) (edge sha : List (List Access)) : Prop where
  wrapper : Replay image.chunks base state (callArgs true ++ [callOp image true]) edge inner
  abi : HashABI c.args c.cpu inner
  memory : inner.mem = state.mem
  path : ProgramExecution (hashSegment image base) inner sha out
  result : HashCall base inner out c.args
  length : sha.length = Crypto.RISCV64.callSteps c.args.sha.bytes.size
  entry : Crypto.RISCV64.CallerEntry (shaBase image base) inner c.args.sha (c.args.input 0).bytes
  nativeReturn : Crypto.RISCV64.runUntilReturn (shaBase image base) inner
    (Crypto.RISCV64.callSteps c.args.sha.bytes.size) = some out
  shaShape : sha = Crypto.HMACSHA256.RISCV64.shaInstructionEvents
    (Crypto.RISCV64.callCode c.args.sha.bytes.size) inner
  returned : out.pc = base + 538#64

set_option maxRecDepth 8192 in
theorem linked_hash {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (ready : TranscriptReady c s) {ops : List Op} {localEvents : List (List Access)}
    (prior : Replay image.chunks base c.cpu ops localEvents s) :
    ∃ inner out edge sha, NativeHashLinked c s inner out edge sha := by
  let t := execute (callArgs true) s
  let inner := called image base true t
  obtain ⟨code, exec⟩ := prior.keeps_code c.wrapper c.wrapper_grants
  obtain ⟨events, branch⟩ := prepared_edge true ready.pc code exec
  have all := prior.append branch
  have reached := call_entry (image := image) (base := base) true s
  have abi : HashABI c.args c.cpu inner := ⟨reached.2.2.1.trans ready.work,
    reached.2.2.2.1.trans ready.digest, reached.2.2.2.2.1.trans ready.stack⟩
  have geometry := hash_resources c inner abi
    (fun p seen => replay_readable all p 1 (c.readable p seen))
    (fun p seen => (replay_writable all p 1).trans (c.writable p seen))
  have atLink : inner.reg 1#5 = base + 538#64 := reached.2.1
  have linkAligned : (inner.reg 1).toNat % 2 = 0 := by
    change (inner.reg 1#5).toNat % 2 = 0
    rw [atLink, BitVec.toNat_add]
    change ((base.toNat + 538) % 2 ^ 64) % 2 = 0
    have := c.baseAligned
    omega
  have encoded : TranscriptOutput inner.mem (inner.reg 10) c.args := by
    change TranscriptOutput inner.mem (inner.reg 10#5) c.args
    rw [reached.2.2.2.2.2, abi.input]
    exact ready.encoding
  obtain ⟨out, sha, path, length, result, entry, nativeReturn, shape⟩ := execute_hash image base inner c.args
    reached.1 linkAligned c.geometry.shaLength encoded geometry (hash_code_retained c all)
  exact ⟨inner, out, events, sha, branch, abi, reached.2.2.2.2.2, path, result, length, entry, nativeReturn, shape, result.returned.trans atLink⟩

end Crypto.Kzg.CellChallenge.RISCV64
