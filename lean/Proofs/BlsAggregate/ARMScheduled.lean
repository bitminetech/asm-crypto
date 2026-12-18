import Proofs.BlsAggregate.ARMAdmission
import Proofs.BlsG1Mul.ARMLocalSchedule
import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardDoubleView
import Proofs.HMACSHA256.BorrowedNative

set_option maxRecDepth 23000
set_option maxHeartbeats 9000000

namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG1Compress.ARM64 (platform_of_view)


open Crypto.BlsFp12Mul.ARM64 (view_mem view_reg)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 restricted_read8)

structure ScheduledResult {base : Address} (c : Call base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlsAggregate.status (entries c.cpu)
  value : ∀ p, reference (entries c.cpu) = .ok p → outputBytes out.mem (output c.cpu).base = p
  failure : BlsAggregate.status (entries c.cpu) ≠ 0#64 → ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(layoutAt c.cpu).area.Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  pc : out.pc = c.cpu.readReg64 .lr
  stackRestored : out.sp = c.cpu.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0

private theorem view_owned_cells (scope : BorrowScope) (s : State) (p : Address)
    (owned : scope.exclusive p) : (view scope s).mem.cells p = s.mem.cells p := by
  change (BlsFp6Mul.RISCV64.restrictMem scope s.mem).cells p = _
  simp [BlsFp6Mul.RISCV64.restrictMem, BlsFp6Mul.RISCV64.restrictPerm,
    show scope.protected p from .inr owned, owned]

private theorem output_cells {base : Address} (c : Call base) {m n : Arm64.Memory}
    (same : ∀ p, (output c.cpu).Contains p → m.cells p = n.cells p) :
    outputBytes m (output c.cpu).base = outputBytes n (output c.cpu).base := by
  apply Vector.ext
  intro i fits
  simp only [outputBytes,Vector.getElem_ofFn]
  let p := (output c.cpu).base + BitVec.ofNat 64 i
  have hit : (output c.cpu).Contains p :=
    caller_region_contains_offset _ c.invocation.placed.dest i (by exact fits)
  exact congrArg UInt8.ofBitVec (read8_of_cell p (same p hit))

private theorem header_eq {base : Address} (c : Call base) : header c.localCPU = header c.cpu := by
  simp only [header,Header.read,listBase,Call.localCPU,view_mem,view_reg,restricted_read64]

private theorem entries_eq {base : Address} (c : Call base) : entries c.localCPU = entries c.cpu := by
  unfold entries
  rw [header_eq]
  unfold Header.signatures
  apply congrArg (fun f : Nat → EthLib.Cryptography.Bls.BLSSignature => List.map f (List.range (header c.cpu).count))
  funext i
  simp only [Header.signatureAt,readMemoryBytes,Call.localCPU,view_mem,restricted_read8]

theorem realize {base : Address} (c : Call base) (env : c.Environment)
    {u : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.localCPU events u) (r : SerialResult c.localCPU u) (plat : BlsG1Compress.ARM64.Platform c.localCPU u) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ ScheduledResult c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  have grants := path.borrowed_accesses (view_scoped (scopeAt base c.cpu) c.cpu.mem)
  obtain ⟨full, fullPath, localOut, outside⟩ := restore_linked_path path c.cpu rfl
  obtain ⟨out, scheduled, cpu, mem⟩ := scheduled_owned fullPath grants env 0 c.cpu rfl (fun _ _ => rfl)
  rw [localOut] at plat
  have platform := platform_of_view (scopeAt base c.cpu) plat
  have reg (x : Arm64.Reg) : out.readReg64 x = full.readReg64 x := by
    simpa only [projection_read64] using (congrArg (fun s : State => s.readReg64 x) cpu).symm
  rw [localOut] at r
  have input := entries_eq c
  refine ⟨out, scheduled, ⟨(reg .x0).trans (r.status.trans (congrArg status input)), ?_, ?_, ?_,
    (congrArg State.pc cpu).symm.trans r.pc, (congrArg State.sp cpu).symm.trans r.stackRestored,
    (congrArg State.status cpu).symm.trans r.live, fun i => (reg _).trans (r.saved i),
    ⟨(reg .x18).trans (platform.regs 18#5 (by decide)),
      (congrArg State.vregs cpu).symm.trans platform.vectors,
      (congrArg State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩⟩, grants⟩
  · intro bytes ok
    have eq := output_cells (m := out.mem) (n := full.mem) c (fun p hit => (mem p (.inr (.inr hit))).symm)
    have kept := output_cells c (fun p hit => view_owned_cells (scopeAt base c.cpu) full p (.inr hit))
    rw [eq,←kept]
    apply r.post.value
    change reference (entries c.localCPU) = _
    rw [input,ok]
  · intro bad p hit
    have h := r.post.failure (by rw [input];exact bad) p hit
    exact (mem p (.inr (.inr hit))).symm.trans
      ((view_owned_cells (scopeAt base c.cpu) full p (.inr hit)).symm.trans (h.trans (view_owned_cells (scopeAt base c.cpu) c.cpu p (.inr hit))))
  · intro p held offStack offOutput
    exact (mem p held).symm.trans (outside p (fun h => h.elim offStack offOutput))

private theorem same_local {base : Address} {a b : Call base} (same : SamePublic a.cpu b.cpu) :
    SamePublic a.localCPU b.localCPU :=
  ⟨⟨same.pc,same.stack,(header_eq a).trans (same.layout.trans (header_eq b).symm),same.dest⟩,
    same.input,same.link,(entries_eq a).trans (same.signatures.trans (entries_eq b).symm)⟩

theorem paired_local {base : Address} (a b : Call base) (same : SamePublic a.cpu b.cpu) :
    ∃ u v e, LinkedExecution (imageAt base) a.localCPU e u ∧
      LinkedExecution (imageAt base) b.localCPU e v ∧ e.length ≤ instructionBound a.cpu ∧
      SerialResult a.localCPU u ∧ SerialResult b.localCPU v := by
  obtain ⟨u,v,e,x,y,n,f,g⟩ := paired_serial a.invocation.resources b.invocation.resources (same_local same)
  have pa : a.localCPU.pc = base := a.pc
  have pb : b.localCPU.pc = base := b.pc
  change LinkedExecution (imageAt a.localCPU.pc) a.localCPU e u at x
  change LinkedExecution (imageAt b.localCPU.pc) b.localCPU e v at y
  change e.length ≤ (entries a.localCPU).length * roundBound + publishBound + 55 at n
  rw [pa] at x
  rw [pb] at y
  rw [entries_eq] at n
  exact ⟨u,v,e,x,y,n,f,g⟩

#print axioms realize
#print axioms paired_local

end Crypto.BlsAggregate.ARM64
