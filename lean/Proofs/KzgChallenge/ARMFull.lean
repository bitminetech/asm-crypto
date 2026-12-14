import Proofs.KzgChallenge.ARMSchedule
import Proofs.BlsFp12Mul.ARMViewReplay

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8 restricted_read64)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure Full (image : Image) (base : Word) where
  cpu : State
  blob : Blob
  commitment : Bytes48
  pc : cpu.pc = base
  baseAligned : base.toNat % 16 = 0
  running : cpu.status = .Running
  enough : 131240 ≤ (cpu.mem.read64 (cpu.readReg64 .x2)).toNat
  stackAligned : cpu.sp.toNat % 16 = 0
  stackAvailable : 512 ≤ cpu.sp.toNat
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  aligned : ∀ r ∈ [blobRegion cpu, commitmentRegion cpu, resultRegion cpu, workRegion cpu], r.base.toNat % 8 = 0
  valid : ∀ r ∈ sharedRegions image base cpu ++ exclusiveRegions cpu, r.Valid
  borrow : ∀ w ∈ exclusiveRegions cpu, ∀ r ∈ sharedRegions image base cpu, w.Disjoint r
  resultWork : (resultRegion cpu).Disjoint (workRegion cpu)
  frameResult : (frame cpu).Disjoint (resultRegion cpu)
  frameWork : (frame cpu).Disjoint (workRegion cpu)
  readable : ∀ p, (scope image base cpu).protected p → cpu.mem.canRead p 1 = true
  write : ∀ p, (scope image base cpu).exclusive p → cpu.mem.canWrite p 1 = true
  load : ∀ r, (text image base r).CodeLoaded cpu.mem
  domainLow : cpu.mem.read64 (domainRegion base).base = 0x4556424f4c425346#64
  domainHigh : cpu.mem.read64 ((domainRegion base).base + 8#64) = 0x5f31565f59464952#64
  radix : (readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.radixRegion (address image base .digest)).base).value =
    Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs cpu.mem (Crypto.Kzg.FrFromDigest.ARM64.constantsRegion (address image base .digest)).base =
    Crypto.Kzg.FrSub.modulusWords
  inverse : cpu.mem.read64 ((Crypto.Kzg.FrFromDigest.ARM64.constantsRegion
    (address image base .digest)).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse
  blobBytes : ∀ i : Fin 131072, cpu.mem.read8 ((blobRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk blob.toArray)[i.val]!.toBitVec
  commitmentBytes : ∀ i : Fin 48, cpu.mem.read8 ((commitmentRegion cpu).base + BitVec.ofNat 64 i.val) =
    (ByteArray.mk commitment.toArray)[i.val]!.toBitVec

variable {image : Image} {base : Word}

private theorem codeHeld (c : Full image base) (r : Routine) (i : Nat)
    (hi : i < (text image base r).code.length) :
    (scope image base c.cpu).protected ((text image base r).base + BitVec.ofNat 64 i) := by
  have inside (a : Region) (mem : a ∈ sharedRegions image base c.cpu) (fits : i < a.bytes) :
      (scope image base c.cpu).protected (a.base + BitVec.ofNat 64 i) :=
    .inl ⟨a, mem, caller_region_contains_offset a (c.valid _ (List.mem_append_left _ mem)) i fits⟩
  cases r with
  | wrapper =>
    apply inside ⟨base, 232⟩ (by simp [sharedRegions])
    have size : (text image base .wrapper).code.length = 232 := by
      change (codeAt image.linked 0#64).code.length = _
      cases image <;> decide +kernel
    rw [size] at hi
    exact hi
  | hash =>
    have k := inside (hashRegion image base) (by simp [sharedRegions])
    cases fast : image.fast <;> simp only [text, hashRegion, fast, Bool.false_eq_true, if_false, if_true] at hi k ⊢
    all_goals exact k hi
  | digest => exact inside (Crypto.Kzg.FrFromDigest.ARM64.codeRegion (address image base .digest)) (by simp [sharedRegions]) hi
  | multiply => exact inside (Crypto.Kzg.FrFromDigest.ARM64.multiplyRegion (address image base .digest)) (by simp [sharedRegions]) hi

noncomputable def Full.project (c : Full image base) : Invocation image base where
  cpu := view (scope image base c.cpu) c.cpu
  original := c.cpu
  projected := rfl
  originalCode := c.load
  blob := c.blob
  commitment := c.commitment
  pc := c.pc
  baseAligned := c.baseAligned
  running := c.running
  stackAligned := c.stackAligned
  stackAvailable := c.stackAvailable
  returnAligned := c.returnAligned
  aligned := c.aligned
  valid := c.valid
  borrow := c.borrow
  resultWork := c.resultWork
  frameResult := c.frameResult
  frameWork := c.frameWork
  enough := by simpa only [view, Arm64.State.setMem, restricted_read64] using c.enough
  authority := view_scoped _ _
  readable := fun p hit => restrict_byte_read hit (c.readable p hit)
  write := fun p hit => restrict_byte_write hit (c.write p hit)
  load := fun r => code_view (c.load r) (codeHeld c r)
  domainLow := (restricted_read64 _ _ _).trans c.domainLow
  domainHigh := (restricted_read64 _ _ _).trans c.domainHigh
  radix := by change (readLimbs (restrictMem _ c.cpu.mem) _).value = _; rw [Digest.readLimbs_view]; exact c.radix
  modulus := by change readLimbs (restrictMem _ c.cpu.mem) _ = _; rw [Digest.readLimbs_view]; exact c.modulus
  inverse := (restricted_read64 _ _ _).trans c.inverse
  blobBytes := fun i => (restricted_read8 _ _ _).trans (c.blobBytes i)
  commitmentBytes := fun i => (restricted_read8 _ _ _).trans (c.commitmentBytes i)

structure Full.Result (c : Full image base) (out : State) : Prop where
  success : out.readReg64 .x0 = 0#64
  value : encode (readLimbs out.mem (resultRegion c.cpu).base) = referenceBytes c.blob c.commitment
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ProfileABI image c.cpu out
  frame : ∀ p, (scope image base c.cpu).protected p → ¬(scope image base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem transport_full {image : Image} {base : Word} {c : Full image base}
    {serial actual : State} (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn (scope image base c.cpu).protected serial.mem actual.mem)
    (result : Full.Result c serial) : Full.Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  refine ⟨(reg _).trans result.success, ?_, (congrArg State.pc cpu).symm.trans result.returned,
    (congrArg State.status cpu).symm.trans result.live,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (vector_registers (congrArg State.vregs cpu).symm).trans result.abi.vectors,
      fun slow => (congrArg State.vregs cpu).symm.trans (result.abi.scalar slow),
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · change encode (readLimbs actual.mem (resultRegion c.project.cpu).base) = _
    rw [← result_limbs (c := c.project) cells]
    exact result.value
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)

set_option maxHeartbeats 2200000 in
theorem Full.execute (c : Full image base) (env : BorrowEnvironment (scope image base c.cpu) (fun _ => True))
    (fpcr : BitVec 32) :
    ∃ out events, Trace c.project events ∧
      FullSchedule image base env fpcr c.cpu events ⟨out, fpcr⟩ ∧
      events.length ≤ fullBound image base c.cpu ∧ Full.Result c out ∧
      ∀ e ∈ events, CallAccess (scope image base c.cpu) (observedAccessEvent e) := by
  obtain ⟨copied, hashed, head, sha, hash⟩ := wrapper_runs_hash c.project
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨small, path, bound, result⟩ := finish_run returned
  obtain ⟨serialHash, liveHash, seen, outsideHash, start, regs, memory, headAccess⟩ :=
    schedule_head hash.prepare hash.hash env fpcr
  have tailAccess := path.borrowed_accesses hash.result.rights
  obtain ⟨serial, ran, exactView, frame⟩ :=
    restore_linked_path (scope := scope image base c.cpu) path serialHash seen
  have original : Full.Result c serial := by
    rw [exactView] at result
    refine ⟨result.success, ?_, result.returned, result.live,
      ⟨result.abi.nonvolatile, result.abi.stack, result.abi.vectors, result.abi.scalar,
       result.abi.fpsr, result.abi.threadPointer⟩, ?_⟩
    · have bytes := result.value
      simp only [Crypto.BlsFp12Mul.ARM64.view_mem, Digest.readLimbs_view] at bytes
      exact bytes
    · intro p held outside
      exact (frame p outside).trans (outsideHash p outside)
  obtain ⟨out, scheduled, cpu, cells⟩ := ran.scheduled_owned env tailAccess
    (head.length + sha.length) liveHash regs memory
  refine ⟨out, _, ⟨copied, hashed, before, head, sha, args, digest, hash, returned, rfl⟩,
    ⟨head, sha, (args ++ digest) ++ returnEvents before, liveHash, ?_, start,
      Crypto.Kzg.FrPow.ARM64.lift_schedule scheduled fpcr⟩,
    bound, transport_full cpu cells original, ?_⟩
  · simp only [List.append_assoc]
  · intro e member
    rw [List.append_assoc (head ++ sha ++ args), List.append_assoc (head ++ sha)] at member
    rcases List.mem_append.mp member with early | late
    · exact headAccess e early
    · rw [← List.append_assoc] at late
      exact tailAccess e late

end Crypto.Kzg.Challenge.ARM64
