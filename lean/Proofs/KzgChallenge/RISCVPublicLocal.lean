import Proofs.KzgChallenge.RISCVReturn
import Proofs.HMACSHA256.RISCV64FrameTrace

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_zero)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.HMACSHA256.RISCV64 (return_events runOpsEvents returnCode)

structure SameRegisters (s t : CPU) : Prop where
  pc : s.pc = t.pc
  link : s.reg 1#5 = t.reg 1#5
  sp : s.reg 2#5 = t.reg 2#5
  output : s.reg 13#5 = t.reg 13#5
  blob : s.reg 10#5 = t.reg 10#5
  commitment : s.reg 11#5 = t.reg 11#5
  scratch : s.reg 12#5 = t.reg 12#5

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i more ih =>
    simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

private def entryBeforeDomain : List Op :=
  moveArguments ++ metadataCode

private def domainAddress : Op := scalar ⟨.auipc 6#5 0x3000#64, 4⟩

private def entryAfterAddress : List Op := domainCode.drop 1 ++ blobArgs

set_option maxRecDepth 8192 in
private theorem domain_address_public {s t : CPU} (pc : s.pc = t.pc)
    (work : s.reg 20#5 = t.reg 20#5) :
    domainAddress.accesses s = domainAddress.accesses t ∧
    PublicFlow [6#5,20#5] (domainAddress.step s) (domainAddress.step t) := by
  constructor
  · change [Access.fetch s.pc 4] = [Access.fetch t.pc 4]
    rw [pc]
  · refine ⟨congrArg (· + 4#64) pc, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simpa (config := {decide := true}) [domainAddress, scalar, liftInstruction, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, pc]
    · simpa (config := {decide := true}) [domainAddress, scalar, liftInstruction, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance] using work

set_option maxHeartbeats 4000000 in
private theorem body_public (image : Image) {s t : CPU} (p : SameRegisters s t) :
    observations (fragmentOps image .entry) s = observations (fragmentOps image .entry) t := by
  let known : List Crypto.RISCV64.Reg := [0#5,1#5,2#5,10#5,11#5,12#5,13#5]
  let after := (publicPath entryBeforeDomain known).getD []
  have cert : publicPath entryBeforeDomain known = some after := by decide +kernel
  have resolve : 20#5 ∈ after := by decide +kernel
  have init : PublicFlow known s t := by
    refine ⟨p.pc, ?_⟩
    intro r hr
    simp only [known, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst r
    · exact (reg_zero s).trans (reg_zero t).symm
    · exact p.link
    · exact p.sp
    · exact p.blob
    · exact p.commitment
    · exact p.scratch
    · exact p.output
  obtain ⟨front, flow⟩ := public_path cert init
  let u := execute entryBeforeDomain s
  let v := execute entryBeforeDomain t
  obtain ⟨addr, next⟩ := domain_address_public (s := u) (t := v) flow.pc (flow.regs _ resolve)
  let post := (publicPath entryAfterAddress [6#5,20#5]).getD []
  have checked : publicPath entryAfterAddress [6#5,20#5] = some post := by decide +kernel
  have finish := (public_path checked next).1
  have split : fragmentOps image .entry = entryBeforeDomain ++ domainAddress :: entryAfterAddress := by
    cases image <;> decide +kernel
  rw [split, observations_append, observations_append, front]
  change _ ++ (domainAddress.accesses u :: observations entryAfterAddress (domainAddress.step u)) =
    _ ++ (domainAddress.accesses v :: observations entryAfterAddress (domainAddress.step v))
  rw [addr, finish]

theorem straight_arguments_public (image : Image) {f : Fragment}
    (kind : f = .toCommitment ∨ f = .hashArgs ∨ f = .digestArgs)
    {s t : CPU} (pc : s.pc = t.pc) :
    observations (fragmentOps image f) s = observations (fragmentOps image f) t := by
  have cert : (publicPath (fragmentOps image f) []).isSome = true := by
    rcases kind with rfl | rfl | rfl <;> cases image <;> decide +kernel
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp cert
  exact (public_path checked ⟨pc, fun _ h => (List.not_mem_nil h).elim⟩).1

private theorem one_copy_public {s t : CPU} (pc : s.pc = t.pc)
    (source : s.reg 14#5 = t.reg 14#5) (dest : s.reg 13#5 = t.reg 13#5)
    (count : s.reg 15#5 = t.reg 15#5) :
    observations copyCode s = observations copyCode t := by
  have cert : (publicPath copyCode [0#5,13#5,14#5,15#5]).isSome = true := by decide +kernel
  obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp cert
  apply (public_path checked ?_).1
  refine ⟨pc, ?_⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h <;> subst r
  · exact (reg_zero s).trans (reg_zero t).symm
  · exact dest
  · exact source
  · exact count

theorem copy_public {s t : CPU} (count done : Nat) (positive : 0 < count) (bound : 8 * count < 2 ^ 64)
    (fit : done ≤ count) (left : CopyGrants s count) (right : CopyGrants t count)
    (pc : s.pc = t.pc) (source : s.reg 14#5 = t.reg 14#5) (dest : s.reg 13#5 = t.reg 13#5)
    (sc : s.reg 15#5 = BitVec.ofNat 64 (8 * count)) (tc : t.reg 15#5 = BitVec.ofNat 64 (8 * count)) :
    copyHistory s done = copyHistory t done := by
  induction done with
  | zero => rfl
  | succ done ih =>
    have l := copy_prefix s count done positive bound (by omega) sc left.separated
    have r := copy_prefix t count done positive bound (by omega) tc right.separated
    simp only [copyHistory, ih (by omega : done ≤ count)]
    rw [one_copy_public (by rw [l.pc, r.pc, pc]) (by rw [l.source, r.source, source])
      (by rw [l.dest, r.dest, dest]) (l.count.trans r.count.symm)]

private theorem lifted_observations (code : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    observations (code.map fun op => Op.core (.core op)) s = runOpsEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change op.accesses s :: observations (rest.map fun op => Op.core (.core op)) (op.step s) =
      op.accesses s :: runOpsEvents rest (op.step s)
    rw [ih]

theorem restore_public (image : Image) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (fragmentOps image .exit) s = observations (fragmentOps image .exit) t := by
  unfold fragmentOps
  rw [exit_decode, Option.getD_some, lifted_observations, lifted_observations, return_events, return_events, pc, sp]

open Crypto.HMACSHA256.RISCV64 (enter_events enteredFrame_pc enteredFrame_sp enteredFrame_reg)

private theorem guard_public {s t : CPU} (pc : s.pc = t.pc) (arg : s.reg 12#5 = t.reg 12#5) :
    observations Qualified.guardCode s = observations Qualified.guardCode t := by
  simp (config := {decide := true}) [Qualified.guardCode, Crypto.Poly1305.RISCV64.scalar, observations,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, pc, arg]

theorem prefix_public (image : Image) {s t : CPU} (p : SameRegisters s t) :
    observations (entryPrefix image) s = observations (entryPrefix image) t := by
  have save : fragmentOps image .save =
      (Crypto.HMACSHA256.RISCV64.enterCode .key).map (fun op => Op.core (.core op)) := by
    cases image <;> decide +kernel
  rw [entryPrefix, observations_append, observations_append, Qualified.save_execution, Qualified.save_execution,
    save, lifted_observations, lifted_observations, enter_events, enter_events, p.pc, p.sp,
    (Qualified.capacity_ops image).1, guard_public (s := Crypto.HMACSHA256.RISCV64.enteredFrame .key s)
      (t := Crypto.HMACSHA256.RISCV64.enteredFrame .key t)
      (by rw [enteredFrame_pc, enteredFrame_pc, p.pc])
      (by rw [enteredFrame_reg _ _ _ (by decide), enteredFrame_reg _ _ _ (by decide), p.scratch])]

theorem entry_public {image : Image} {base : Addr} {a b : Invocation image base}
    (p : SameRegisters a.cpu b.cpu) :
    observations (entryOps image) a.cpu = observations (entryOps image) b.cpu := by
  have start (c : Invocation image base) :
      execute (entryPrefix image) c.cpu = Qualified.passed (framed c.cpu) := by
    rw [entryPrefix, Crypto.X25519.Add.RISCV64.execute_append]
    exact Qualified.enough_effect _ _ (header_outside c) c.enough
  have eq : SameRegisters (Qualified.passed (framed a.cpu)) (Qualified.passed (framed b.cpu)) := by
    constructor <;> simp (config := {decide := true}) [Qualified.passed, framed, enteredFrame_pc,
      enteredFrame_sp, enteredFrame_reg, p.pc, p.link, p.sp, p.output, p.blob, p.commitment, p.scratch]
  rw [entryOps, observations_append, observations_append, start, start, body_public image eq,
    prefix_public image p]

theorem exit_public (image : Image) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (finishOps image) s = observations (finishOps image) t := by
  rw [finishOps, observations_append, observations_append, skip_short, skip_short,
    restore_public image (s := s.advance 4) (t := t.advance 4) (by exact congrArg (· + 4#64) pc) sp,
    (Qualified.capacity_ops image).2.2]
  change [[Access.fetch s.pc 2]] ++ _ = [[Access.fetch t.pc 2]] ++ _
  rw [pc]

end Crypto.Kzg.Challenge.RISCV64
