import Proofs.KzgChallenge.RISCVCallEdge
import Proofs.KzgChallenge.RISCVWorkspacePath

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op Replay execute loaded CodeGrants)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions ShaCode ProgramExecution)

theorem replay_permissions {bytes : List (Array UInt8)} {base : Addr} {s out : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events out) :
    ∀ p, out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => intro p; rfl
  | step _ _ _ ih => intro p; exact (ih p).trans (Op.permissions _ _ p)

theorem replay_frame {bytes : List (Array UInt8)} {base : Addr} {s out : CPU}
    {ops : List Op} {events : List (List Access)} (run : Replay bytes base s ops events out)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    ∀ p, ¬scope.exclusive p → out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => intro p _; rfl
  | @step s out op ops events fetch grant later ih =>
    intro p outOfScope
    have noWrite : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases h : (s.mem.perm p).w && !(s.mem.perm p).x
      · rfl
      · exact (outOfScope (rights.write p h)).elim
    exact (ih (rights.preserved (Op.permissions op s)) p outOfScope).trans
      (Op.protected_cell _ _ p grant noWrite)

structure HashPath {image : Image} {base : Addr} (c : Invocation image base)
    (w : CPU) (ops : List Op) (events sha : List (List Access)) (entry out : CPU) : Prop where
  work : ∃ workOps workEvents, WorkspacePath c w workOps workEvents
  wrapper : Replay image.chunks base c.cpu ops events entry
  count : events.length = 98390
  shape : ∃ workOps workEvents, WorkspacePath c w workOps workEvents ∧
    events = (workEvents ++ Crypto.Poly1305.RISCV64.observations (fragmentOps image .hashArgs) w) ++
      [[.fetch (base + BitVec.ofNat 64 (callOffset true)) 4]]
  link : entry.reg 1#5 = base + 186#64
  abi : HashABI c.cpu entry
  serial : ProgramExecution (hashSegment image base) entry sha out
  length : sha.length = Crypto.RISCV64.callSteps (message c.blob c.commitment).bytes.size
  result : HashCall base entry out c.blob c.commitment
  shaEntry : Crypto.RISCV64.CallerEntry (hashTarget image base) entry (message c.blob c.commitment) 131200
  shaReturned : Crypto.RISCV64.runUntilReturn (hashTarget image base) entry
    (Crypto.RISCV64.callSteps (message c.blob c.commitment).bytes.size) = some out
  shaShape : sha = Crypto.HMACSHA256.RISCV64.shaInstructionEvents
    (Crypto.RISCV64.callCode (message c.blob c.commitment).bytes.size) entry
  digest : Crypto.Kzg.FrFromDigest.digestAt out.mem (scratchData c.cpu + 131200#64) =
    (Crypto.Reference.sha256 (message c.blob c.commitment)).2
  returned : out.pc = base + 186#64
  scratch : out.reg 20#5 = scratchData c.cpu
  destination : out.reg 9#5 = c.cpu.reg 13#5
  stack : out.reg 2#5 = c.cpu.reg 2#5 - 112#64
  frame : ∀ p, ¬(workRegion c.cpu).Contains p →
    ¬(Crypto.HMACSHA256.regionSlice (ownedStack c.cpu) 0 480).Contains p →
      out.mem.cells p = (framed c.cpu).mem.cells p

private theorem hash_code {image : Image} {base : Addr} (c : Invocation image base)
    {inner : CPU} {ops : List Op} {events : List (List Access)} (run : Replay image.chunks base c.cpu ops events inner) :
    ShaCode (hashTarget image base) inner.mem := by
  have region : Crypto.RISCV64.callerImage (hashTarget image base) ∈ sharedRegions image base c.cpu := by
    simp [sharedRegions]
  have noStore (p : Addr) (h : (Crypto.RISCV64.callerImage (hashTarget image base)).Contains p) :
      ¬(scope image base c.cpu).exclusive p := by
    rintro ⟨w, member, hit⟩
    exact c.borrow w member _ region p ⟨hit, h⟩
  exact c.hash.preserved (fun p h => replay_frame run c.permissions p (noStore p h))
    (replay_permissions run) (fun p n => replay_readable run p n)

set_option maxHeartbeats 5500000 in
theorem runs_hash {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ w ops events sha entry out, HashPath c w ops events sha entry out := by
  obtain ⟨w, workOps, workEvents, work⟩ := runs_workspace c
  obtain ⟨code, grants⟩ := work.path.keeps_code c.wrapper c.wrapper_grants
  have data : Crypto.Poly1305.RISCV64.DataGrants (fragmentOps image .hashArgs) w := by
    rw [(exact_callee_args image).1]
    exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨argsEvents, argsRun⟩ := fetched_fragment image base .hashArgs w work.pc code grants data
  have effect : execute (fragmentOps image .hashArgs) w = readyCallee w true := by
    rw [(exact_callee_args image).1, callee_argument_effect]
  rw [effect] at argsRun
  have argc : argsEvents.length = 4 := by
    rw [argsRun.event_count, (exact_callee_args image).1]
    rfl
  let args := readyCallee w true
  have branchPC : args.pc = base + BitVec.ofNat 64 (callOffset true) := by
    change w.pc + 14#64 = _
    rw [work.pc, BitVec.add_assoc]
    rfl
  have earlier := work.path.append argsRun
  obtain ⟨freshCode, freshGrants⟩ := earlier.keeps_code c.wrapper c.wrapper_grants
  have edge := edge_path image base true args branchPC freshCode freshGrants
  have prefixRun := earlier.append edge
  let inner := called image base true args
  have abi : HashABI c.cpu inner := by
    have registers (r : Crypto.RISCV64.Reg) :
        inner.reg r = (args.put 1#5 (base + BitVec.ofNat 64 (callOffset true + 4))).reg r := rfl
    constructor <;> rw [registers]
    all_goals simp (config := {decide := true}) [args, readyCallee, work.work, work.stack]
  have geometry := hash_resources c inner abi (fun p consumes => replay_readable prefixRun p 1 (c.readable p consumes))
    (fun p owns => (replay_writable prefixRun p 1).trans (c.writable p owns))
  have aligned : (inner.reg 1).toNat % 2 = 0 := by
    change (inner.reg 1#5).toNat % 2 = 0
    have link : inner.reg 1#5 = base + 186#64 := by
      simp (config := {decide := true}) [inner, called, callOffset, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
    rw [link, BitVec.toNat_add]
    change ((base.toNat + 186) % 2 ^ 64) % 2 = 0
    have := c.baseAligned
    omega
  have encoded : Crypto.HMACSHA256.EncodedByteList inner.mem (inner.reg 10) (message c.blob c.commitment) := by
    change Crypto.HMACSHA256.EncodedByteList w.mem (inner.reg 10#5) (message c.blob c.commitment)
    rw [abi.input]
    exact work.encoded
  obtain ⟨out, hashTrace, actual, count, result, shaEntry, shaReturned, shaShape⟩ :=
    execute_hash image base inner c.blob c.commitment rfl aligned encoded geometry (hash_code c prefixRun)
  have digest := result.result
  rw [abi.output] at digest
  have link : inner.reg 1#5 = base + 186#64 := by
    simp (config := {decide := true}) [inner, called, callOffset, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  refine ⟨w, _, _, hashTrace, inner, out, ⟨workOps, workEvents, work⟩, prefixRun,
    by simp [work.length, argc], ⟨workOps, workEvents, work, by
      rw [argsRun.observations_eq, ← branchPC]⟩, link, abi, actual, count, result, shaEntry, shaReturned, shaShape, digest, result.returned.trans link, ?_, ?_,
    result.stack.trans abi.stack, ?_⟩
  · have preserved := congrArg (fun v : Vector Addr 8 => v[4]) result.saved
    change out.reg 20#5 = inner.reg 20#5 at preserved
    have arg : inner.reg 20#5 = w.reg 20#5 := by
      change (args.put 1#5 (base + BitVec.ofNat 64 (callOffset true + 4))).reg 20#5 = _
      simp (config := {decide := true}) [args, readyCallee]
    exact preserved.trans (arg.trans work.work)
  · have preserved := congrArg (fun v : Vector Addr 8 => v[1]) result.saved
    change out.reg 9#5 = inner.reg 9#5 at preserved
    have arg : inner.reg 9#5 = w.reg 9#5 := by
      change (args.put 1#5 (base + BitVec.ofNat 64 (callOffset true + 4))).reg 9#5 = _
      simp (config := {decide := true}) [args, readyCallee]
    exact preserved.trans (arg.trans work.result)
  · intro p noWork noStack
    have stack : Crypto.RISCV64.callerStack inner = Crypto.HMACSHA256.regionSlice (ownedStack c.cpu) 0 480 := by
      have addr : inner.reg 2#5 - 480#64 = c.cpu.reg 2#5 - 592#64 + 0#64 := by
        rw [abi.stack, BitVec.sub_sub, BitVec.add_zero]
        rfl
      exact congrArg (fun p : Addr => (⟨p, 480⟩ : Crypto.Baseline.Region)) addr
    have output : Crypto.RISCV64.callerOutput inner = hashOutput (scratchData c.cpu) :=
      congrArg (fun p : Addr => (⟨p, 32⟩ : Crypto.Baseline.Region)) abi.output
    have valid := c.valid (workRegion c.cpu) (List.mem_append_right _ (by simp [exclusiveRegions]))
    have kept := result.frame p (fun hit => noStack (stack ▸ hit)) (fun hit =>
      noWork (Crypto.HMACSHA256.regionSlice_inside _ _ _ valid (by change _ ≤ 131232; decide) p (output ▸ hit)))
    exact kept.trans (work.frame p noWork)

end Crypto.Kzg.Challenge.RISCV64
