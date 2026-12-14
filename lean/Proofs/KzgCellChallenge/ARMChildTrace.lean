import Proofs.KzgCellChallenge.ARMReturn
import Proofs.KzgFrFromDigest.ARMTrace
import Proofs.ARM64.ImportedConfidentialCall

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode restore_code_events)
open Crypto.Kzg.Challenge.ARM64.Digest (Passing Execution)

structure SamePublic {image : Image} {base : Word} (a b : Invocation image base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  output : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  work : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2
  request : a.request.base = b.request.base
  commitmentCount : a.args.commitments.size = b.args.commitments.size
  cellCount : a.args.entries.size = b.args.entries.size
  table : a.request.table = b.request.table
  pointers : a.request.pointers.toList = b.request.pointers.toList
  commitmentIndices : a.request.commitmentIndices = b.request.commitmentIndices
  cellIndices : a.request.cellIndices = b.request.cellIndices
  cells : a.request.cells = b.request.cells
  proofs : a.request.proofs = b.request.proofs

theorem SamePublic.digest {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) :
    (a.args.digest (a.cpu.readReg64 .x2)).base = (b.args.digest (b.cpu.readReg64 .x2)).base := by
  change a.cpu.readReg64 .x2 + BitVec.ofNat 64 (inputExtent a.args.commitments.size a.args.entries.size) =
    b.cpu.readReg64 .x2 + BitVec.ofNat 64 (inputExtent b.args.commitments.size b.args.entries.size)
  rw [same.work, same.commitmentCount, same.cellCount]

theorem call_events_public (site : CallSite) (image : Image) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    callEvents site image s = callEvents site image t := by
  have standard (u : State) :
      decodedEvents site.arguments u =
        [⟨u.pc, u.pc + 4#64, u.sp, u.sp, []⟩,
         ⟨u.pc + 4#64, u.pc + 4#64 + 4#64, u.sp, u.sp, []⟩] := by
    cases site <;> rfl
  unfold callEvents
  rw [standard, standard, pc, sp]
  exact congrArg (fun observation => [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩] ++ [observation])
    (Crypto.AES128CTR.ARM64.call_observation_public (s := site.argState s) (t := site.argState t) _
      (congrArg (· + 8#64) pc) (by cases site <;> exact sp))

theorem hash_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {outA outB hashedA hashedB : State}
    {setupA setupB traceA traceB : List InstructionObservation}
    (left : HashPath a outA hashedA setupA traceA) (right : HashPath b outB hashedB setupB traceB) :
    traceA = traceB := by
  let s := CallSite.hash.entry image base outA
  let t := CallSite.hash.entry image base outB
  have l := hash_regs left.ready
  have r := hash_regs right.ready
  have length : a.args.sha.bytes.size = b.args.sha.bytes.size := by
    unfold Inputs.sha
    rw [message_size, message_size, same.commitmentCount, same.cellCount]
  have link : (CallSite.hash.entry image base outA).readReg64 .lr = (CallSite.hash.entry image base outB).readReg64 .lr := rfl
  cases left.run with
  | scalar slow _ one =>
    cases right.run with
    | sha fast _ _ _ => simp [slow] at fast
    | scalar _ _ two =>
      obtain ⟨lExtent, lEntry⟩ := one.caller
      obtain ⟨rExtent, rEntry⟩ := two.caller
      have agree : SamePublicCall s t :=
        ⟨l.1.trans (same.work.trans r.1.symm),
          l.2.1.trans (same.digest.trans r.2.1.symm),
          l.2.2.2.2.trans ((congrArg (· - 96#64) same.stack).trans r.2.2.2.2.symm),
          rfl, lEntry.offsetValue.trans rEntry.offsetValue.symm⟩
      exact (sha256_observations_equal (shaBase image base) s t _ _
        (caller_entry_inputs _ _ _ lExtent lEntry) (caller_entry_inputs _ _ _ rExtent rEntry)
        agree length hashedA hashedB _ _ one.trace two.trace).1

  | sha fast pa _ one =>
    rw [pa] at l link
    cases right.run with
    | scalar slow _ _ => simp [slow] at fast
    | sha _ pb _ two =>
      rw [pb] at r link
      have eq := Accelerated.same_trace one.hash two.hash length
        (l.2.2.2.2.trans ((congrArg (· - 96#64) same.stack).trans r.2.2.2.2.symm))
        (l.1.trans (same.work.trans r.1.symm)) (l.2.1.trans (same.digest.trans r.2.1.symm)) link
      rw [eq]

private theorem digest_child_public {base : Word} {s t outA outB : State}
    {hA : Passing base s} {hB : Passing base t} {traceA traceB : List InstructionObservation}
    (left : Execution hA traceA outA) (right : Execution hB traceB outB)
    (sp : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (output : s.readReg64 .x1 = t.readReg64 .x1) (link : s.readReg64 .lr = t.readReg64 .lr) :
    traceA = traceB := by
  obtain ⟨a₀, a₁, a₂, pathA, eqA⟩ := left.trace
  obtain ⟨b₀, b₁, b₂, pathB, eqB⟩ := right.trace
  rw [eqA, eqB]
  apply Crypto.Kzg.FrFromDigest.ARM64.public_trace _ pathA pathB
  exact ⟨sp, input, output, link⟩

theorem digest_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {u v hashU hashV resultU resultV : State}
    {setupU setupV shaU shaV argsU argsV frU frV : List InstructionObservation}
    {left : HashPath a u hashU setupU shaU} {right : HashPath b v hashV setupV shaV}
    (one : BeforeReturn left resultU argsU frU) (two : BeforeReturn right resultV argsV frV) :
    argsU = argsV ∧ frU = frV := by
  have l := left.digest_arguments
  have r := right.digest_arguments
  have pc := left.exitPC.trans right.exitPC.symm
  have stack := l.2.2.1.trans ((congrArg (· - 96#64) same.stack).trans r.2.2.1.symm)
  refine ⟨one.wrapperTrace.trans ((call_events_public .digest image _ _ pc stack).trans two.wrapperTrace.symm), ?_⟩
  exact digest_child_public one.digestRun two.digestRun stack (l.2.1.trans (same.digest.trans r.2.1.symm))
    (l.1.trans (same.output.trans r.1.symm)) rfl

theorem return_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {u v hashU hashV resultU resultV : State}
    {setupU setupV shaU shaV argsU argsV frU frV : List InstructionObservation}
    {left : HashPath a u hashU setupU shaU} {right : HashPath b v hashV setupV shaV}
    (one : BeforeReturn left resultU argsU frU) (two : BeforeReturn right resultV argsV frV) :
    decodedEvents (restoreCode 96#64) resultU = decodedEvents (restoreCode 96#64) resultV := by
  have l := restoration_ready one
  have r := restoration_ready two
  rw [restore_code_events _ _ l.aligned l.readable, restore_code_events _ _ r.aligned r.readable]
  have linkU := l.preserved ⟨1, by decide⟩
  have linkV := r.preserved ⟨1, by decide⟩
  change resultU.mem.read64 (resultU.sp + 8#64) = a.cpu.readReg64 .lr at linkU
  change resultV.mem.read64 (resultV.sp + 8#64) = b.cpu.readReg64 .lr at linkV
  rw [one.returned, two.returned, linkU, linkV, l.stack, r.stack, same.stack, same.link]

end Crypto.Kzg.CellChallenge.ARM64
